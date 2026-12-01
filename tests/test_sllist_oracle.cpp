#include "sllist_ops.hpp"
#include "sllist_spec_model.hpp"
#include "test_helpers.hpp"
#include <catch2/catch_test_macros.hpp>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <forward_list>
#include <iterator>
#include <memory>
#include <optional>
#include <random>
#include <sstream>
#include <string>
#include <utility>
#include <variant>

// Oracle tests: random sequences of operations on several sl::list are checked
// step by step against two oracles:
// - spec::Model, an executable version of models/sllist/main.tla: values,
//   node addresses (stability, reuse, freshness) and results must match;
// - std::forward_list, an independent implementation: values and value
//   results must match.

using namespace sllist_ops; // NOLINT(google-build-using-namespace)

namespace {

using FL = std::forward_list<int>;
using FLs = std::array<FL, kSlots>;

constexpr std::size_t kMaxLen = 12;  // keep lists short: more interesting interactions
constexpr unsigned kDefaultRuns = 300; // override with SLLIST_ORACLE_RUNS
constexpr std::size_t kSteps = 200;

struct RandomBytes {
  std::mt19937 gen;
  std::uint8_t byte() {return static_cast<std::uint8_t>(gen());}
};

// Same step on std::forward_list. Returns the value result, if any.
std::optional<Result> apply_fl(FLs& fls, Step const& s) {
  FL& l = fls[s.slot];
  auto at = [&](std::size_t pos) {return std::next(l.begin(), static_cast<std::ptrdiff_t>(pos));};
  std::optional<Result> r;
  std::visit(overloads{
    [&](PushFront const& op) {l.push_front(op.v);},
    [&](PushRangeFront const& op) {l.insert_after(l.before_begin(), op.vals.begin(), op.vals.end());},
    [&](PushRangeFrontFrom const& op) {
      FL const src = fls[op.src];
      l.insert_after(l.before_begin(), src.begin(), src.end());
    },
    [&](InsertAfter const& op) {l.insert_after(at(op.pos), op.v);},
    [&](InsertRangeAfter const& op) {l.insert_after(at(op.pos), op.vals.begin(), op.vals.end());},
    [&](InsertRangeAfterFrom const& op) {
      FL const src = fls[op.src];
      l.insert_after(at(op.pos), src.begin(), src.end());
    },
    [&](EraseAfter const& op) {
      if (std::next(at(op.pos)) != l.end()) l.erase_after(at(op.pos));
    },
    [&](EraseRangeAfter const& op) {l.erase_after(at(op.b), at(op.e));},
    [&](PopFront const&) {
      if (l.empty()) {
        r = None{};
      } else {
        r = Val{l.front()};
        l.pop_front();
      }
    },
    [&](Reverse const&) {l.reverse();},
    [&](Clear const&) {l.clear();},
    [&](SetValue const& op) {*at(op.pos) = op.v;},
    [&](one_of<MoveAssign, MoveConstruct> auto const& op) {
      l = std::move(fls[op.src]);
      fls[op.src].clear();
    },
    [&](one_of<CopyAssign, CopyConstruct> auto const& op) {
      FL const src = fls[op.src];
      l = src;
    },
    [&](one_of<ConvertingAssign, RangeConstruct> auto const& op) {l.assign(op.vals.begin(), op.vals.end());},
    [&](Compare const& op) {
      FL const& o = fls[op.other];
      r = Cmp{sign(l <=> o), l == o, l < o};
    },
    [&](Swap const& op) {std::swap(l, fls[op.other]);},
  }, s.op);
  return r;
}

struct RunStats {
  std::array<std::size_t, std::variant_size_v<Op>> executed{}; // per op kind
};

// Runs `steps` random steps. Returns a failure report, if any.
std::optional<std::string> run(unsigned seed, std::size_t steps, RunStats& stats) {
  auto state = std::make_shared<test_helpers::AllocState>();
  Slots slots = make_slots(Alloc(state));
  spec::Model model;
  FLs fls;
  RandomBytes rnd{std::mt19937(seed)};
  std::ostringstream trace;
  for (std::size_t k = 0; k < steps; ++k) {
    Step const s = decode_step(rnd, model.lengths());
    if (!enabled(model.lengths(), s, kMaxLen)) continue;
    ++stats.executed[s.op.index()];
    trace << "  " << s << "\n";
    auto fail = [&](std::string const& what) {
      std::ostringstream os;
      os << "seed " << seed << ", step " << k << ": " << what << "\ntrace:\n" << trace.str();
      return os.str();
    };

    auto const expected = model.expect(s);
    auto const fl_result = apply_fl(fls, s);
    Result const result = apply(slots, s);

    spec::Model::Lists observed;
    for (std::size_t i = 0; i < kSlots; ++i) {
      auto o = spec::observe(slots[i], kMaxLen);
      if (!o) return fail("l" + std::to_string(i) + " is longer than allowed (cycle?)");
      observed[i] = std::move(*o);
    }
    if (auto e = model.check(expected, result, observed)) return fail("spec oracle: " + *e);

    for (std::size_t i = 0; i < kSlots; ++i) {
      if (!std::ranges::equal(slots[i], fls[i])) return fail("forward_list oracle: values of l" + std::to_string(i) + " differ");
    }
    if (fl_result && *fl_result != result) {
      std::ostringstream os;
      os << "forward_list oracle: result " << result << ", expected " << *fl_result;
      return fail(os.str());
    }

    long len_sum = 0;
    for (auto const& l : observed) len_sum += static_cast<long>(l.size());
    if (state->live != len_sum) return fail("allocator: " + std::to_string(state->live) + " live nodes for " + std::to_string(len_sum) + " list nodes");
  }
  return std::nullopt;
}

unsigned runs() {
  char const* env = std::getenv("SLLIST_ORACLE_RUNS"); // NOLINT(concurrency-mt-unsafe)
  return env != nullptr ? static_cast<unsigned>(std::stoul(env)) : kDefaultRuns;
}

} // namespace

TEST_CASE("sl::list oracle: random operation sequences refine main.tla") {
  RunStats stats;
  unsigned const n = runs();
  for (unsigned seed = 0; seed < n; ++seed) {
    if (auto failure = run(seed, kSteps, stats)) FAIL(*failure);
  }
  // Guard against a vacuous test: every kind of operation was exercised.
  for (std::size_t kind = 0; kind < stats.executed.size(); ++kind) {
    INFO("op kind " << kind);
    CHECK(stats.executed[kind] > n);
  }
}
