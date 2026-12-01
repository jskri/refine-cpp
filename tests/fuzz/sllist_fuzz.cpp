#include "sllist_ops.hpp"
#include "test_helpers.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <new>
#include <set>
#include <variant>
#include <vector>

// Fuzz target for sl::list (libFuzzer interface).
//
// The input bytes are decoded into a sequence of operations (sllist_ops::Step)
// on kSlots lists. Checks are model-free: no crash, no failed assert, no
// sanitizer report (memory errors, leaks, UB), and after every step:
// - every list traversal terminates (no cycle) and node addresses are non-null
//   and pairwise distinct, across all lists (WellFormed),
// - empty() == (begin() == end()) (EmptyBeginEnd),
// - the allocator's live node count is the sum of the lengths.
// If bit 0 of the first byte is set, allocations fail at random; operations
// with the strong guarantee must then leave all lists unchanged.
//
// Set the SLLIST_FUZZ_TRACE environment variable to print the steps.

using namespace sllist_ops; // NOLINT(google-build-using-namespace)

namespace {

constexpr std::size_t kMaxLen = 32;

struct ByteReader {
  std::uint8_t const* data;
  std::size_t size;
  std::size_t i = 0;
  [[nodiscard]] bool done() const {return i >= size;}
  std::uint8_t byte() {return i < size ? data[i++] : 0;} // NOLINT(cppcoreguidelines-pro-bounds-pointer-arithmetic)
};

[[noreturn]] void fail(char const* what, int line) {
  std::fprintf(stderr, "sllist_fuzz: check failed: %s (line %d)\n", what, line); // NOLINT(cppcoreguidelines-pro-type-vararg)
  std::abort();
}

#define FUZZ_CHECK(cond) do {if (!(cond)) fail(#cond, __LINE__);} while (false) // NOLINT(cppcoreguidelines-macro-usage)

struct Observed {
  std::vector<const void*> addrs;
  std::vector<int> vals;
  friend bool operator==(Observed const&, Observed const&) = default;
};

// Bounded traversal: a list longer than kMaxLen is a cycle (or a broken bound).
Observed observe(List const& l) {
  Observed o;
  for (auto it = l.begin(); it != l.end(); ++it) {
    FUZZ_CHECK(o.addrs.size() < kMaxLen);
    o.addrs.push_back(&*it);
    o.vals.push_back(*it);
  }
  return o;
}

std::array<Observed, kSlots> observe_all(Slots const& slots) {
  std::array<Observed, kSlots> r;
  for (std::size_t i = 0; i < kSlots; ++i) r[i] = observe(slots[i]);
  return r;
}

void check_invariants(Slots const& slots, test_helpers::AllocState const& st) {
  std::set<const void*> all;
  long total = 0;
  for (auto const& l : slots) {
    FUZZ_CHECK(l.empty() == (l.begin() == l.end()));
    Observed const o = observe(l);
    for (auto const* a : o.addrs) {
      FUZZ_CHECK(a != nullptr);
      FUZZ_CHECK(all.insert(a).second);
    }
    total += static_cast<long>(o.addrs.size());
  }
  FUZZ_CHECK(st.live == total);
}

// Operations that only give the basic guarantee: if an allocation fails, the
// lists are valid but may have changed.
bool basic_guarantee_only(Op const& op) {
  return std::holds_alternative<CopyAssign>(op) || std::holds_alternative<ConvertingAssign>(op);
}

} // namespace

extern "C" int LLVMFuzzerTestOneInput(std::uint8_t const* data, std::size_t size) {
  static bool const trace = std::getenv("SLLIST_FUZZ_TRACE") != nullptr; // NOLINT(concurrency-mt-unsafe)
  ByteReader in{data, size};
  bool const inject_failures = (in.byte() & 1U) != 0;
  auto st = std::make_shared<test_helpers::AllocState>();
  {
    Slots slots = make_slots(Alloc(st));
    while (!in.done()) {
      Lens const lens = lengths(slots);
      Step const s = decode_step(in, lens);
      if (!enabled(lens, s, kMaxLen)) continue;
      if (trace) std::cerr << s << '\n';
      auto const before = observe_all(slots);
      if (inject_failures) st->fail_in = in.byte() % 4 == 0 ? in.byte() % 4 : -1;
      try {
        apply(slots, s);
      } catch (std::bad_alloc const&) {
        if (trace) std::cerr << "  -> bad_alloc\n";
        if (!basic_guarantee_only(s.op)) FUZZ_CHECK(observe_all(slots) == before);
      }
      st->fail_in = -1;
      check_invariants(slots, *st);
    }
  }
  FUZZ_CHECK(st->live == 0); // destructors freed every node
  return 0;
}
