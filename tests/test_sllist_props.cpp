#include "refine/sllist.hpp"
#include "test_helpers.hpp"
#include <catch2/catch_test_macros.hpp>
#include <exception>
#include <rapidcheck.h>
#include <rapidcheck/state.h>
#include <algorithm>
#include <compare>
#include <cstddef>
#include <iterator>
#include <memory>
#include <new>
#include <optional>
#include <ostream>
#include <ranges>
#include <set>
#include <utility>
#include <vector>

// Property tests: laws of models/sllist/main.tla checked on random inputs
// (RapidCheck), without a reference implementation.
//
// Most properties relate the list before and after an operation, as the spec's
// step invariants (*DefStep, NewNodesFreshStep, ...) do: each node of l' is
// either a given node of l (same address, i.e. the node did not move) or a new
// node (an address not used before). Node addresses are those of values.
//
// RapidCheck's Catch integration targets Catch2 v2, hence rc::check is called
// directly. Use the RC_PARAMS environment variable to tune runs (e.g.
// RC_PARAMS="max_success=10000").

namespace sl = rf::sl;

namespace {

using Alloc = test_helpers::CAPocma<int>;
using List = sl::list<int, Alloc>;

// Values and node addresses of a list (⟦l⟧).
struct Snap {
  std::vector<const void*> addrs;
  std::vector<int> vals;
  friend bool operator==(Snap const&, Snap const&) = default;
};

template<typename L>
Snap snap(L const& l) {
  Snap s;
  for (auto const& v : l) {
    s.addrs.push_back(&v);
    s.vals.push_back(v);
  }
  return s;
}

rc::Gen<int> gen_value() {return rc::gen::inRange(0, 4);}
rc::Gen<std::vector<int>> gen_values() {return rc::gen::container<std::vector<int>>(gen_value());}

List make(std::vector<int> const& v, Alloc const& a = Alloc()) {
  List l(a);
  l.push_range_front(v);
  return l;
}

List::iterator at(List& l, std::size_t pos) {return std::next(l.begin(), static_cast<std::ptrdiff_t>(pos));}

std::size_t index_of(List& l, List::iterator it) {return static_cast<std::size_t>(std::distance(l.begin(), it));}

// Origin of each node of l': index of the same node in l, or nullopt for a new node.
using Origin = std::vector<std::optional<std::size_t>>;

Origin range(std::size_t b, std::size_t e) {
  Origin o;
  for (std::size_t i = b; i < e; ++i) o.emplace_back(i);
  return o;
}

Origin fresh(std::size_t n) {return Origin(n, std::nullopt);}

Origin operator+(Origin a, Origin const& b) {
  a.insert(a.end(), b.begin(), b.end());
  return a;
}

// Nodes of `after` are those of `before` given by `origin`, or new nodes, whose
// addresses are pairwise distinct and not in `before` nor in `used`.
void assert_nodes(Snap const& before, Snap const& after, Origin const& origin,
                  std::vector<const void*> const& used = {}) {
  RC_ASSERT(after.addrs.size() == origin.size());
  std::set<const void*> new_addrs;
  for (std::size_t i = 0; i < origin.size(); ++i) {
    if (origin[i]) {
      RC_ASSERT((after.addrs[i] == before.addrs[*origin[i]]));
    } else {
      RC_ASSERT(!std::ranges::contains(before.addrs, after.addrs[i]));
      RC_ASSERT(!std::ranges::contains(used, after.addrs[i]));
      RC_ASSERT(new_addrs.insert(after.addrs[i]).second);
    }
  }
}

template<typename F>
void check(char const* description, F&& f) {
  REQUIRE(rc::check(description, std::forward<F>(f)));
}

} // namespace

///////////////////////////////////////////////////////////////////////////////
// Step invariants of single operations
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list property: push_front (PushFrontDefStep)") {
  check("push_front adds a new node in front", [] {
    auto const v = *gen_values();
    auto const x = *gen_value();
    List l = make(v);
    Snap const s0 = snap(l);
    auto it = l.push_front(x);
    Snap const s1 = snap(l);
    RC_ASSERT((it == l.begin()));
    RC_ASSERT(s1.vals.front() == x);
    RC_ASSERT(std::ranges::equal(s1.vals | std::views::drop(1), v));
    assert_nodes(s0, s1, fresh(1) + range(0, v.size()));
  });
}

TEST_CASE("sl::list property: push_front then pop_front is the identity") {
  check("pop_front returns the pushed value and restores the list", [] {
    auto const v = *gen_values();
    auto const x = *gen_value();
    List l = make(v);
    Snap const s0 = snap(l);
    l.push_front(x);
    RC_ASSERT(l.pop_front() == std::optional<int>(x));
    RC_ASSERT(snap(l) == s0);
  });
}

TEST_CASE("sl::list property: pop_front (PopFrontDefStep)") {
  check("pop_front removes the first node", [] {
    auto const v = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    auto const r = l.pop_front();
    if (v.empty()) {
      RC_ASSERT(!r.has_value());
      RC_ASSERT(snap(l) == s0);
    } else {
      RC_ASSERT(r == std::optional<int>(v.front()));
      assert_nodes(s0, snap(l), range(1, v.size()));
    }
  });
}

TEST_CASE("sl::list property: insert_after (InsertAfterDefStep)") {
  check("insert_after adds a new node after the given one", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    auto const x = *gen_value();
    List l = make(v);
    Snap const s0 = snap(l);
    auto it = l.insert_after(at(l, j), x);
    Snap const s1 = snap(l);
    RC_ASSERT(index_of(l, it) == j + 1);
    RC_ASSERT(*it == x);
    assert_nodes(s0, s1, range(0, j + 1) + fresh(1) + range(j + 1, v.size()));
  });
}

TEST_CASE("sl::list property: insert_after then erase_after is the identity") {
  check("erase_after removes the inserted node", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    List l = make(v);
    Snap const s0 = snap(l);
    l.insert_after(at(l, j), *gen_value());
    auto it = l.erase_after(at(l, j));
    RC_ASSERT(snap(l) == s0);
    RC_ASSERT(index_of(l, it) == j + 1);
  });
}

TEST_CASE("sl::list property: insert_range_after (InsertRangeAfterDefStep)") {
  check("insert_range_after adds new nodes after the given one", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    auto const r = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    auto it = l.insert_range_after(at(l, j), r);
    Snap const s1 = snap(l);
    RC_ASSERT(index_of(l, it) == j + r.size()); // last inserted, or the given node
    RC_ASSERT(std::ranges::equal(s1.vals | std::views::drop(j + 1) | std::views::take(r.size()), r));
    assert_nodes(s0, s1, range(0, j + 1) + fresh(r.size()) + range(j + 1, v.size()));
  });
}

TEST_CASE("sl::list property: insert_range_after is repeated insert_after") {
  check("same values as inserting one by one", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    auto const r = *gen_values();
    List l1 = make(v);
    List l2 = make(v);
    l1.insert_range_after(at(l1, j), r);
    auto it = at(l2, j);
    for (int x : r) it = l2.insert_after(it, x);
    RC_ASSERT(snap(l1).vals == snap(l2).vals);
  });
}

TEST_CASE("sl::list property: push_range_front (PushRangeFrontDefStep)") {
  check("push_range_front adds new nodes in front", [] {
    auto const v = *gen_values();
    auto const r = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    auto it = l.push_range_front(r);
    Snap const s1 = snap(l);
    if (r.empty()) {
      RC_ASSERT((it == l.begin()));
    } else {
      RC_ASSERT(index_of(l, it) == r.size() - 1);
    }
    RC_ASSERT(std::ranges::equal(s1.vals | std::views::take(r.size()), r));
    assert_nodes(s0, s1, fresh(r.size()) + range(0, v.size()));
  });
}

TEST_CASE("sl::list property: push_range_front is repeated push_front, reversed") {
  check("same values as pushing the reversed range one by one", [] {
    auto const v = *gen_values();
    auto const r = *gen_values();
    List l1 = make(v);
    List l2 = make(v);
    l1.push_range_front(r);
    for (int x : r | std::views::reverse) l2.push_front(x);
    RC_ASSERT(snap(l1).vals == snap(l2).vals);
  });
}

TEST_CASE("sl::list property: erase_after (EraseAfterDefStep)") {
  check("erase_after removes the next node, if any", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    List l = make(v);
    Snap const s0 = snap(l);
    auto it = l.erase_after(at(l, j));
    Snap const s1 = snap(l);
    RC_ASSERT(index_of(l, it) == j + 1);
    if (j + 1 == v.size()) {
      RC_ASSERT(s1 == s0); // erase after the last: no-op
    } else {
      assert_nodes(s0, s1, range(0, j + 1) + range(j + 2, v.size()));
    }
  });
}

TEST_CASE("sl::list property: erase_range_after (EraseRangeAfterDefStep)") {
  check("erase_range_after(b, e) removes the nodes strictly between b and e", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const b = *rc::gen::inRange<std::size_t>(0, v.size());
    auto const e = *rc::gen::inRange<std::size_t>(b + 1, v.size() + 1); // e may be end
    List l = make(v);
    Snap const s0 = snap(l);
    auto const e_it = at(l, e);
    auto it = l.erase_range_after(at(l, b), e_it);
    Snap const s1 = snap(l);
    RC_ASSERT((it == e_it));
    RC_ASSERT(s1.vals.size() == v.size() - (e - b - 1));
    assert_nodes(s0, s1, range(0, b + 1) + range(e, v.size()));
  });
}

TEST_CASE("sl::list property: reverse (ReverseDefStep)") {
  check("reverse reverses the order of nodes", [] {
    auto const v = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    l.reverse();
    Origin o;
    for (std::size_t i = v.size(); i-- > 0;) o.emplace_back(i);
    assert_nodes(s0, snap(l), o);
  });
}

TEST_CASE("sl::list property: reverse is an involution") {
  check("reversing twice restores the list, nodes included", [] {
    List l = make(*gen_values());
    Snap const s0 = snap(l);
    l.reverse();
    l.reverse();
    RC_ASSERT(snap(l) == s0);
  });
}

TEST_CASE("sl::list property: clear (ClearDefStep)") {
  check("clear empties the list and frees all nodes", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    List l = make(*gen_values(), Alloc(st));
    l.clear();
    RC_ASSERT(l.empty());
    RC_ASSERT(st->live == 0);
  });
}

TEST_CASE("sl::list property: set value through an iterator (SetValue)") {
  check("only the value of the node changes", [] {
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    auto const x = *gen_value();
    List l = make(v);
    Snap const s0 = snap(l);
    *at(l, j) = x;
    Snap const s1 = snap(l);
    auto expected = v;
    expected[j] = x;
    RC_ASSERT(s1.vals == expected);
    RC_ASSERT((s1.addrs == s0.addrs));
  });
}

///////////////////////////////////////////////////////////////////////////////
// Two lists: Steal, Assign
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list property: move assignment (StealDefStep)") {
  check("the target gets the source's nodes, the source is empty", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    List l1 = make(*gen_values(), Alloc(st));
    List l2 = make(*gen_values(), Alloc(st));
    Snap const s2 = snap(l2);
    l1 = std::move(l2);
    RC_ASSERT(snap(l1) == s2);
    RC_ASSERT(l2.empty()); // NOLINT(bugprone-use-after-move,clang-analyzer-cplusplus.Move)
    RC_ASSERT(st->live == static_cast<long>(s2.vals.size()));
  });
}

TEST_CASE("sl::list property: move construction (StealDefStep)") {
  check("the new list gets the source's nodes, the source is empty", [] {
    List l2 = make(*gen_values());
    Snap const s2 = snap(l2);
    List l1(std::move(l2));
    RC_ASSERT(snap(l1) == s2);
    RC_ASSERT(l2.empty()); // NOLINT(bugprone-use-after-move,clang-analyzer-cplusplus.Move)
  });
}

TEST_CASE("sl::list property: copy assignment (AssignDefStep)") {
  check("existing nodes are reused, missing ones are new", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    auto const v1 = *gen_values();
    auto const v2 = *gen_values();
    List l1 = make(v1, Alloc(st));
    List const l2 = make(v2, Alloc(st));
    Snap const s1 = snap(l1);
    Snap const s2 = snap(l2);
    l1 = l2;
    Snap const s1b = snap(l1);
    RC_ASSERT(s1b.vals == v2);
    RC_ASSERT(snap(l2) == s2);
    std::size_t const kept = std::min(v1.size(), v2.size());
    assert_nodes(s1, s1b, range(0, kept) + fresh(v2.size() - kept), s2.addrs);
    RC_ASSERT(st->live == static_cast<long>(2 * v2.size()));
  });
}

TEST_CASE("sl::list property: copy self-assignment is a no-op") {
  check("nodes and values are unchanged", [] {
    List l = make(*gen_values());
    Snap const s0 = snap(l);
    List const& self = l;
    l = self;
    RC_ASSERT(snap(l) == s0);
  });
}

TEST_CASE("sl::list property: swap exchanges nodes") {
  check("each list gets the other's nodes", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    List l1 = make(*gen_values(), Alloc(st));
    List l2 = make(*gen_values(), Alloc(st));
    Snap const s1 = snap(l1);
    Snap const s2 = snap(l2);
    swap(l1, l2);
    RC_ASSERT(snap(l1) == s2);
    RC_ASSERT(snap(l2) == s1);
  });
}

///////////////////////////////////////////////////////////////////////////////
// Node stability: inserting does not lose nodes, erasing does not gain nodes.
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list property: insertions do not lose nodes (InsertPushReverseDoNotLoseNodesStep)") {
  check("every node of l is in l'", [] {
    auto const v = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    int const op = *rc::gen::inRange(0, 5);
    auto pos = [&] {return *rc::gen::inRange<std::size_t>(0, v.size());};
    RC_PRE(op == 0 || op == 3 || op == 4 || !v.empty());
    switch (op) {
      case 0: l.push_front(*gen_value()); break;
      case 1: l.insert_after(at(l, pos()), *gen_value()); break;
      case 2: l.insert_range_after(at(l, pos()), *gen_values()); break;
      case 3: l.push_range_front(*gen_values()); break;
      default: l.reverse(); break;
    }
    Snap const s1 = snap(l);
    for (auto const* a : s0.addrs) RC_ASSERT(std::ranges::contains(s1.addrs, a));
  });
}

TEST_CASE("sl::list property: erasures do not gain nodes (ErasePopReverseDoNotGainNodesStep)") {
  check("every node of l' is in l", [] {
    auto const v = *gen_values();
    List l = make(v);
    Snap const s0 = snap(l);
    int const op = *rc::gen::inRange(0, 4);
    RC_PRE(op >= 2 || !v.empty());
    switch (op) {
      case 0: l.erase_after(at(l, *rc::gen::inRange<std::size_t>(0, v.size()))); break;
      case 1: {
        auto const b = *rc::gen::inRange<std::size_t>(0, v.size());
        auto const e = *rc::gen::inRange<std::size_t>(b + 1, v.size() + 1);
        l.erase_range_after(at(l, b), at(l, e));
        break;
      }
      case 2: l.pop_front(); break;
      default: l.reverse(); break;
    }
    Snap const s1 = snap(l);
    for (auto const* a : s1.addrs) RC_ASSERT(std::ranges::contains(s0.addrs, a));
  });
}

///////////////////////////////////////////////////////////////////////////////
// Comparisons (CompareThreeWay laws), with an equivalence that is not
// equality: only `key` takes part in comparisons.
///////////////////////////////////////////////////////////////////////////////

namespace {

struct Keyed {
  int key;
  int payload;
  friend bool operator==(Keyed const& a, Keyed const& b) {return a.key == b.key;}
  friend std::weak_ordering operator<=>(Keyed const& a, Keyed const& b) {return a.key <=> b.key;}
  friend std::ostream& operator<<(std::ostream& os, Keyed const& k) {return os << k.key << "/" << k.payload;}
};

using KList = sl::list<Keyed>;

KList gen_klist() {
  auto const v = *rc::gen::container<std::vector<Keyed>>(rc::gen::build<Keyed>(
    rc::gen::set(&Keyed::key, rc::gen::inRange(0, 3)),
    rc::gen::set(&Keyed::payload, rc::gen::inRange(0, 100))));
  return KList(std::from_range, v);
}

int sgn(std::weak_ordering o) {return o < 0 ? -1 : (o > 0 ? 1 : 0);}

} // namespace

TEST_CASE("sl::list property: comparison is reflexive (CompareThreeWayReflexive)") {
  check("l <=> l is equivalent", [] {
    KList const l = gen_klist();
    RC_ASSERT(sgn(l <=> l) == 0);
    RC_ASSERT(l == l);
    RC_ASSERT(!(l < l));
  });
}

TEST_CASE("sl::list property: comparison is antisymmetric (CompareThreeWayAntisymmetric)") {
  check("sign(a <=> b) == -sign(b <=> a)", [] {
    KList const a = gen_klist();
    KList const b = gen_klist();
    RC_ASSERT(sgn(a <=> b) == -sgn(b <=> a));
  });
}

TEST_CASE("sl::list property: equivalence is element-wise (CompareThreeWayEqual)") {
  check("a <=> b == 0 iff same length and equivalent elements", [] {
    KList const a = gen_klist();
    KList const b = gen_klist();
    bool const elementwise = std::ranges::distance(a) == std::ranges::distance(b) &&
      std::ranges::equal(a, b, [](Keyed const& x, Keyed const& y) {return x.key == y.key;});
    RC_ASSERT((sgn(a <=> b) == 0) == elementwise);
  });
}

TEST_CASE("sl::list property: comparison is transitive") {
  check("a <= b and b <= c imply a <= c", [] {
    KList const a = gen_klist();
    KList const b = gen_klist();
    KList const c = gen_klist();
    RC_PRE(std::is_lteq(a <=> b) && std::is_lteq(b <=> c));
    RC_ASSERT(std::is_lteq(a <=> c));
  });
}

TEST_CASE("sl::list property: ==, < and <=> agree") {
  check("== and < are consistent with <=>", [] {
    KList const a = gen_klist();
    KList const b = gen_klist();
    RC_ASSERT((a == b) == (sgn(a <=> b) == 0));
    RC_ASSERT((a < b) == (sgn(a <=> b) < 0));
  });
}

TEST_CASE("sl::list property: a proper prefix is less") {
  check("a < a ++ r for non-empty r", [] {
    auto const v = *gen_values();
    auto r = *gen_values();
    RC_PRE(!r.empty());
    List const a = make(v);
    auto w = v;
    w.insert(w.end(), r.begin(), r.end());
    List const b = make(w);
    RC_ASSERT(a < b);
    RC_ASSERT(std::is_lt(a <=> b));
  });
}

///////////////////////////////////////////////////////////////////////////////
// Strong exception guarantee
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list property: insertions are all or nothing (strong guarantee)") {
  check("if an allocation fails, nodes, values and allocations are unchanged", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    auto const v = *gen_values();
    RC_PRE(!v.empty());
    List l = make(v, Alloc(st));
    Snap const s0 = snap(l);
    auto const r = *gen_values();
    auto const j = *rc::gen::inRange<std::size_t>(0, v.size());
    int const op = *rc::gen::inRange(0, 3);
    st->fail_in = *rc::gen::inRange<long>(0, static_cast<long>(r.size()) + 1);
    bool threw = false;
    try {
      switch (op) {
        case 0: l.insert_range_after(at(l, j), r); break;
        case 1: l.push_range_front(r); break;
        default: l.insert_after(at(l, j), *gen_value()); break;
      }
    } catch (std::bad_alloc const&) {
      threw = true;
    }
    st->fail_in = -1;
    RC_TAG(threw ? "threw" : "did not throw");
    if (threw) {
      RC_ASSERT(snap(l) == s0);
      RC_ASSERT(st->live == static_cast<long>(v.size()));
    }
  });
}

///////////////////////////////////////////////////////////////////////////////
// Stateful: random command sequences, with shrinking to a minimal failing one.
// The model is the sequence of values; each command checks its step invariant.
///////////////////////////////////////////////////////////////////////////////

namespace {

using Model = std::vector<int>;
using Cmd = rc::state::Command<Model, List>;

std::size_t gen_pos(Model const& m) {return m.empty() ? 0 : *rc::gen::inRange<std::size_t>(0, m.size());}

// Checks values against the model's next state, and nodes against `origin`.
void assert_step(Model const& next, Snap const& before, List const& l, Origin const& origin) {
  Snap const after = snap(l);
  RC_ASSERT(after.vals == next);
  assert_nodes(before, after, origin);
}

struct PushFrontCmd : Cmd {
  int x = *gen_value();
  void apply(Model& m) const override {m.insert(m.begin(), x);}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.push_front(x);
    assert_step(nextState(m), s, l, fresh(1) + range(0, m.size()));
  }
  void show(std::ostream& os) const override {os << "push_front(" << x << ")";}
};

struct PopFrontCmd : Cmd {
  void apply(Model& m) const override {if (!m.empty()) m.erase(m.begin());}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    auto r = l.pop_front();
    RC_ASSERT(r == (m.empty() ? std::nullopt : std::optional<int>(m.front())));
    assert_step(nextState(m), s, l, m.empty() ? Origin{} : range(1, m.size()));
  }
  void show(std::ostream& os) const override {os << "pop_front()";}
};

struct InsertAfterCmd : Cmd {
  std::size_t j;
  int x = *gen_value();
  explicit InsertAfterCmd(Model const& m) : j(gen_pos(m)) {}
  void checkPreconditions(Model const& m) const override {RC_PRE(j < m.size());}
  void apply(Model& m) const override {m.insert(m.begin() + static_cast<std::ptrdiff_t>(j) + 1, x);}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    auto it = l.insert_after(at(l, j), x);
    RC_ASSERT(index_of(l, it) == j + 1);
    assert_step(nextState(m), s, l, range(0, j + 1) + fresh(1) + range(j + 1, m.size()));
  }
  void show(std::ostream& os) const override {os << "insert_after(#" << j << ", " << x << ")";}
};

struct InsertRangeAfterCmd : Cmd {
  std::size_t j;
  std::vector<int> r = *gen_values();
  explicit InsertRangeAfterCmd(Model const& m) : j(gen_pos(m)) {}
  void checkPreconditions(Model const& m) const override {RC_PRE(j < m.size());}
  void apply(Model& m) const override {m.insert(m.begin() + static_cast<std::ptrdiff_t>(j) + 1, r.begin(), r.end());}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    auto it = l.insert_range_after(at(l, j), r);
    RC_ASSERT(index_of(l, it) == j + r.size());
    assert_step(nextState(m), s, l, range(0, j + 1) + fresh(r.size()) + range(j + 1, m.size()));
  }
  void show(std::ostream& os) const override {os << "insert_range_after(#" << j << ", " << rc::toString(r) << ")";}
};

struct PushRangeFrontCmd : Cmd {
  std::vector<int> r = *gen_values();
  void apply(Model& m) const override {m.insert(m.begin(), r.begin(), r.end());}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.push_range_front(r);
    assert_step(nextState(m), s, l, fresh(r.size()) + range(0, m.size()));
  }
  void show(std::ostream& os) const override {os << "push_range_front(" << rc::toString(r) << ")";}
};

struct EraseAfterCmd : Cmd {
  std::size_t j;
  explicit EraseAfterCmd(Model const& m) : j(gen_pos(m)) {}
  void checkPreconditions(Model const& m) const override {RC_PRE(j < m.size());}
  void apply(Model& m) const override {
    if (j + 1 < m.size()) m.erase(m.begin() + static_cast<std::ptrdiff_t>(j) + 1);
  }
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.erase_after(at(l, j));
    assert_step(nextState(m), s, l, j + 1 < m.size() ? range(0, j + 1) + range(j + 2, m.size()) : range(0, m.size()));
  }
  void show(std::ostream& os) const override {os << "erase_after(#" << j << ")";}
};

struct EraseRangeAfterCmd : Cmd {
  std::size_t b;
  std::size_t e;
  explicit EraseRangeAfterCmd(Model const& m)
    : b(gen_pos(m)), e(*rc::gen::inRange<std::size_t>(b + 1, std::max(b + 1, m.size()) + 1)) {}
  void checkPreconditions(Model const& m) const override {RC_PRE(b < e && e <= m.size());}
  void apply(Model& m) const override {
    m.erase(m.begin() + static_cast<std::ptrdiff_t>(b) + 1, m.begin() + static_cast<std::ptrdiff_t>(e));
  }
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.erase_range_after(at(l, b), at(l, e));
    assert_step(nextState(m), s, l, range(0, b + 1) + range(e, m.size()));
  }
  void show(std::ostream& os) const override {os << "erase_range_after(#" << b << ", #" << e << ")";}
};

struct ReverseCmd : Cmd {
  void apply(Model& m) const override {std::ranges::reverse(m);}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.reverse();
    Origin o;
    for (std::size_t i = m.size(); i-- > 0;) o.emplace_back(i);
    assert_step(nextState(m), s, l, o);
  }
  void show(std::ostream& os) const override {os << "reverse()";}
};

struct ClearCmd : Cmd {
  void apply(Model& m) const override {m.clear();}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    l.clear();
    assert_step(nextState(m), s, l, {});
  }
  void show(std::ostream& os) const override {os << "clear()";}
};

struct SetValueCmd : Cmd {
  std::size_t j;
  int x = *gen_value();
  explicit SetValueCmd(Model const& m) : j(gen_pos(m)) {}
  void checkPreconditions(Model const& m) const override {RC_PRE(j < m.size());}
  void apply(Model& m) const override {m[j] = x;}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    *at(l, j) = x;
    assert_step(nextState(m), s, l, range(0, m.size()));
  }
  void show(std::ostream& os) const override {os << "*#" << j << " = " << x;}
};

struct AssignCmd : Cmd {
  std::vector<int> r = *gen_values();
  void apply(Model& m) const override {m = r;}
  void run(Model const& m, List& l) const override {
    Snap const s = snap(l);
    List const src = make(r, l.get_allocator());
    l = src;
    std::size_t const kept = std::min(m.size(), r.size());
    assert_step(nextState(m), s, l, range(0, kept) + fresh(r.size() - kept));
  }
  void show(std::ostream& os) const override {os << "operator=(" << rc::toString(r) << ")";}
};

} // namespace

TEST_CASE("sl::list property: random command sequences (stateful)") {
  check("every command satisfies its step invariant", [] {
    auto st = std::make_shared<test_helpers::AllocState>();
    List l{Alloc(st)};
    rc::state::check(Model{}, l, rc::state::gen::execOneOfWithArgs<
      PushFrontCmd, PopFrontCmd, InsertAfterCmd, InsertRangeAfterCmd, PushRangeFrontCmd,
      EraseAfterCmd, EraseRangeAfterCmd, ReverseCmd, ClearCmd, SetValueCmd, AssignCmd>());
    RC_ASSERT(st->live == static_cast<long>(std::ranges::distance(l)));
  });
}
