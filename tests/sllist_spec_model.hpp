#pragma once
#include "sllist_ops.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Executable version of models/sllist/main.tla, used as a test oracle.
//
// A list is the spec's sequence of nodes, without the end node (whose address
// is NullAddr = nullptr). Each spec action is transliterated as a function from
// `l` to `<<l', result'>>`.
//
// The spec chooses new addresses with CHOOSE (_NewAddr, _NewAddrs,
// _NewAddrsSet); the implementation is free to pick any address satisfying the
// CHOOSE predicate. So the model marks the nodes it creates as `fresh`, takes
// their addresses from the implementation, and checks the predicate: not
// NullAddr, pairwise distinct, and not in the given set of used addresses.

namespace spec {

using sllist_ops::kSlots;

struct Node {
  const void* addr;
  int val;
  friend bool operator==(Node const&, Node const&) = default;
};
using List = std::vector<Node>; // ⟦l⟧ without the end node

// Node of l', where `fresh` nodes get their address from the implementation.
struct ENode {
  const void* addr;
  int val;
  bool fresh;
};
using EList = std::vector<ENode>;

// result' = l'[index].addr, where l'[Len(l')] is the end node.
struct AddrAt {std::size_t index;};
using EResult = std::variant<sllist_ops::None, sllist_ops::Addr, sllist_ops::Val, sllist_ops::Cmp, AddrAt>;

// <<l', result'>>, plus the addresses new nodes must avoid.
struct Out {
  EList l;
  EResult result;
  std::vector<const void*> used; // _NewAddr*(...) argument
};

///////////////////////////////////////////////////////////////////////////////
// Helpers (main.tla "Helpers" section)
///////////////////////////////////////////////////////////////////////////////

inline std::vector<const void*> addrs(List const& l) { // _Addrs(l)
  std::vector<const void*> r;
  for (auto const& n : l) r.push_back(n.addr);
  return r;
}

inline std::vector<int> vals(List const& l) {
  std::vector<int> r;
  for (auto const& n : l) r.push_back(n.val);
  return r;
}

inline ENode kept(Node const& n) {return {n.addr, n.val, false};}
inline ENode fresh(int v) {return {nullptr, v, true};}

inline const void* begin_addr(List const& l) {return l.empty() ? nullptr : l[0].addr;} // Begin(l)

///////////////////////////////////////////////////////////////////////////////
// Actions. `j`, `b`, `e` are _IndexOf(l, addr) for the address arguments.
///////////////////////////////////////////////////////////////////////////////

inline Out push_front(List const& l, int v) {
  Out o{{fresh(v)}, AddrAt{0}, addrs(l)};
  for (auto const& n : l) o.l.push_back(kept(n));
  return o;
}

inline Out insert_after(List const& l, std::size_t j, int v) {
  Out o{{}, AddrAt{j + 1}, addrs(l)};
  for (std::size_t i = 0; i < l.size(); ++i) {
    o.l.push_back(kept(l[i]));
    if (i == j) o.l.push_back(fresh(v));
  }
  return o;
}

inline Out insert_range_after(List const& l, std::size_t j, std::vector<int> const& seq) {
  Out o{{}, AddrAt{j + seq.size()}, addrs(l)};
  if (seq.empty()) o.result = sllist_ops::Addr{l[j].addr};
  for (std::size_t i = 0; i < l.size(); ++i) {
    o.l.push_back(kept(l[i]));
    if (i == j) for (int v : seq) o.l.push_back(fresh(v));
  }
  return o;
}

inline Out push_range_front(List const& l, std::vector<int> const& seq) {
  Out o{{}, AddrAt{seq.size() - 1}, addrs(l)};
  if (seq.empty()) o.result = sllist_ops::Addr{begin_addr(l)};
  for (int v : seq) o.l.push_back(fresh(v));
  for (auto const& n : l) o.l.push_back(kept(n));
  return o;
}

inline Out erase_after(List const& l, std::size_t j) {
  Out o{{}, AddrAt{j + 1}, {}};
  for (std::size_t i = 0; i < l.size(); ++i) {
    if (i != j + 1) o.l.push_back(kept(l[i])); // erase after the last: no-op
  }
  return o;
}

inline Out erase_range_after(List const& l, std::size_t b, std::size_t e) {
  Out o{{}, sllist_ops::Addr{e == l.size() ? nullptr : l[e].addr}, {}};
  for (std::size_t i = 0; i < l.size(); ++i) {
    if (i <= b || i >= e) o.l.push_back(kept(l[i]));
  }
  return o;
}

inline Out pop_front(List const& l) {
  if (l.empty()) return {{}, sllist_ops::None{}, {}};
  Out o{{}, sllist_ops::Val{l[0].val}, {}};
  for (std::size_t i = 1; i < l.size(); ++i) o.l.push_back(kept(l[i]));
  return o;
}

inline Out reverse(List const& l) {
  Out o{{}, sllist_ops::None{}, {}};
  for (auto it = l.rbegin(); it != l.rend(); ++it) o.l.push_back(kept(*it));
  return o;
}

inline Out clear() {return {{}, sllist_ops::None{}, {}};}

inline Out steal(List const& src) {
  Out o{{}, sllist_ops::None{}, {}};
  for (auto const& n : src) o.l.push_back(kept(n));
  return o;
}

// `src_addrs` is _Addrs(src), which may be unknown (empty) for a src of another type.
inline Out assign(List const& l, std::vector<int> const& src_vals, std::vector<const void*> const& src_addrs) {
  Out o{{}, sllist_ops::None{}, addrs(l)};
  o.used.insert(o.used.end(), src_addrs.begin(), src_addrs.end());
  for (std::size_t i = 0; i < src_vals.size(); ++i) {
    o.l.push_back(i < l.size() ? ENode{l[i].addr, src_vals[i], false} : fresh(src_vals[i]));
  }
  return o;
}

inline Out set_value(List const& l, std::size_t j, int v) {
  Out o{{}, sllist_ops::None{}, {}};
  for (auto const& n : l) o.l.push_back(kept(n));
  o.l[j].val = v;
  return o;
}

// CompareThreeWay(l1, l2, Cmp) with Cmp the three-way comparison of ints.
inline int compare_three_way(List const& l1, List const& l2) {
  std::size_t n = 0; // _LongestCommonPrefixSize(l1, l2)
  while (n < l1.size() && n < l2.size() && l1[n].val == l2[n].val) ++n;
  if (l1.size() == n) return l2.size() == n ? 0 : -1;
  if (l2.size() == n) return 1;
  return l1[n].val < l2[n].val ? -1 : 1;
}

///////////////////////////////////////////////////////////////////////////////
// Model of kSlots lists, stepped with sllist_ops::Step.
///////////////////////////////////////////////////////////////////////////////

class Model {
public:
  using Lists = std::array<List, kSlots>;

  struct Expected {
    std::array<std::optional<Out>, kSlots> outs; // nullopt: list unchanged
    std::size_t target;
  };

  [[nodiscard]] Lists const& lists() const {return lists_;}

  [[nodiscard]] sllist_ops::Lens lengths() const {
    sllist_ops::Lens lens{};
    for (std::size_t i = 0; i < kSlots; ++i) lens[i] = lists_[i].size();
    return lens;
  }

  // <<l', result'>> of every list for step `s` (assumed enabled).
  [[nodiscard]] Expected expect(sllist_ops::Step const& s) const {
    using namespace sllist_ops; // NOLINT(google-build-using-namespace)
    Expected x{{}, s.slot};
    List const& l = lists_[s.slot];
    auto& out = x.outs[s.slot];
    std::visit(overloads{
      [&](PushFront const& op) {out = push_front(l, op.v);},
      [&](PushRangeFront const& op) {out = push_range_front(l, op.vals);},
      [&](PushRangeFrontFrom const& op) {out = push_range_front(l, vals(lists_[op.src]));},
      [&](InsertAfter const& op) {out = insert_after(l, op.pos, op.v);},
      [&](InsertRangeAfter const& op) {out = insert_range_after(l, op.pos, op.vals);},
      [&](InsertRangeAfterFrom const& op) {out = insert_range_after(l, op.pos, vals(lists_[op.src]));},
      [&](EraseAfter const& op) {out = erase_after(l, op.pos);},
      [&](EraseRangeAfter const& op) {out = erase_range_after(l, op.b, op.e);},
      [&](sllist_ops::PopFront const&) {out = pop_front(l);},
      [&](sllist_ops::Reverse const&) {out = reverse(l);},
      [&](sllist_ops::Clear const&) {out = clear();},
      [&](SetValue const& op) {out = set_value(l, op.pos, op.v);},
      [&](one_of<MoveAssign, MoveConstruct> auto const& op) {
        out = steal(lists_[op.src]);
        x.outs[op.src] = clear();
      },
      [&](CopyAssign const& op) {out = assign(l, vals(lists_[op.src]), addrs(lists_[op.src]));},
      [&](ConvertingAssign const& op) {out = assign(l, op.vals, {});},
      [&](CopyConstruct const& op) {out = push_range_front({}, vals(lists_[op.src]));},
      [&](RangeConstruct const& op) {out = push_range_front({}, op.vals);},
      [&](Compare const& op) {
        out = Out{{}, make_cmp(compare_three_way(l, lists_[op.other])), {}};
        for (auto const& n : l) out->l.push_back(kept(n));
      },
      [&](Swap const& op) {
        out = steal(lists_[op.other]);
        if (op.other != s.slot) x.outs[op.other] = steal(l);
      },
    }, s.op);
    // Constructors have no result.
    if (std::holds_alternative<CopyConstruct>(s.op) || std::holds_alternative<RangeConstruct>(s.op)) {
      out->result = None{};
    }
    return x;
  }

  // Check the implementation's state (`observed`, one traversal per list) and
  // result against `x`. On success, the model takes the observed state.
  // Returns an error message on failure.
  std::optional<std::string> check(Expected const& x, sllist_ops::Result const& actual, Lists const& observed) {
    std::ostringstream err;
    for (std::size_t s = 0; s < kSlots; ++s) {
      EList expected;
      std::vector<const void*> used;
      if (x.outs[s]) {
        expected = x.outs[s]->l;
        used = x.outs[s]->used;
      } else {
        for (auto const& n : lists_[s]) expected.push_back(kept(n));
      }
      List const& obs = observed[s];
      if (obs.size() != expected.size()) {
        err << "l" << s << ": length " << obs.size() << ", expected " << expected.size();
        return err.str();
      }
      std::set<const void*> new_addrs;
      for (std::size_t i = 0; i < obs.size(); ++i) {
        if (obs[i].val != expected[i].val) {
          err << "l" << s << "[" << i << "]: value " << obs[i].val << ", expected " << expected[i].val;
          return err.str();
        }
        if (!expected[i].fresh) {
          if (obs[i].addr != expected[i].addr) {
            err << "l" << s << "[" << i << "]: node " << obs[i].addr << ", expected existing node " << expected[i].addr;
            return err.str();
          }
        } else if (obs[i].addr == nullptr || std::ranges::contains(used, obs[i].addr) ||
                   !new_addrs.insert(obs[i].addr).second) {
          err << "l" << s << "[" << i << "]: new node " << obs[i].addr
              << " has an address that is null, already used, or not distinct (_NewAddr*)";
          return err.str();
        }
      }
    }
    // WellFormed, and lists are disjoint (precondition of Steal).
    std::set<const void*> all;
    for (auto const& l : observed) {
      for (auto const& n : l) {
        if (n.addr == nullptr || !all.insert(n.addr).second) {
          err << "address " << n.addr << " is null or appears twice";
          return err.str();
        }
      }
    }
    // result'
    EResult const& er = x.outs[x.target]->result;
    sllist_ops::Result expected_result = sllist_ops::None{};
    std::visit(sllist_ops::overloads{
      [&](AddrAt const& at) {
        List const& l2 = observed[x.target];
        expected_result = sllist_ops::Addr{at.index == l2.size() ? nullptr : l2[at.index].addr};
      },
      [&](auto const& r) {expected_result = r;},
    }, er);
    if (actual != expected_result) {
      err << "result: " << actual << ", expected " << expected_result;
      return err.str();
    }
    lists_ = observed;
    return std::nullopt;
  }

private:
  Lists lists_{};
};

// ⟦l⟧ of an sl::list (bounded traversal: a cycle is reported as too long).
template<typename L>
std::optional<List> observe(L const& l, std::size_t max_len) {
  List r;
  for (auto it = l.begin(); it != l.end(); ++it) {
    if (r.size() == max_len) return std::nullopt;
    r.push_back({&*it, *it});
  }
  return r;
}

} // namespace spec
