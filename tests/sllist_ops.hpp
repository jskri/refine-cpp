#pragma once
#include "refine/sllist.hpp"
#include "test_helpers.hpp"
#include <array>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <memory>
#include <optional>
#include <ostream>
#include <ranges>
#include <utility>
#include <variant>
#include <vector>

// Operations on sl::list mirroring the actions of models/sllist/main.tla,
// shared by the oracle tests and the fuzz harness.
//
// A Step applies an Op to one of kSlots lists (the "target"). Node arguments
// are positions in the traversal of the target (0..len, len standing for
// end()), i.e. indexes in the spec's sequence of nodes. ⟦it⟧, the spec address
// of an iterator, is addr_of(l, it): the address of the node's value, which is
// stable for the node's lifetime, or nullptr (NullAddr) for end().

namespace sllist_ops {

namespace sl = rf::sl;
using test_helpers::one_of;
using test_helpers::overloads;

// Move assignment steals nodes, so the allocator must propagate on move
// assignment. All slots share one AllocState, so their allocators compare equal.
using Alloc = test_helpers::CAPocma<int>;
using List = sl::list<int, Alloc>;

inline constexpr std::size_t kSlots = 3;
inline constexpr int kValues = 4; // small value domain: frequent equal prefixes
using Slots = std::array<List, kSlots>;
using Lens = std::array<std::size_t, kSlots>;

inline Slots make_slots(Alloc const& a) {return {List(a), List(a), List(a)};}

///////////////////////////////////////////////////////////////////////////////
// Ops. The comment gives the corresponding spec action(s) on the target `l`.
///////////////////////////////////////////////////////////////////////////////

struct PushFront            {int v;};                                  // PushFront(v)
struct PushRangeFront       {std::vector<int> vals;};                  // PushRangeFront(vals)
struct PushRangeFrontFrom   {std::size_t src;};                        // PushRangeFront(⟦src⟧), src may be l
struct InsertAfter          {std::size_t pos; int v;};                 // InsertAfter(⟦pos⟧, v)
struct InsertRangeAfter     {std::size_t pos; std::vector<int> vals;}; // InsertRangeAfter(⟦pos⟧, vals)
struct InsertRangeAfterFrom {std::size_t pos; std::size_t src;};       // InsertRangeAfter(⟦pos⟧, ⟦src⟧), src may be l
struct EraseAfter           {std::size_t pos;};                        // EraseAfter(⟦pos⟧)
struct EraseRangeAfter      {std::size_t b; std::size_t e;};           // EraseRangeAfter(⟦b⟧, ⟦e⟧)
struct PopFront             {};                                        // PopFront
struct Reverse              {};                                        // Reverse
struct Clear                {};                                        // Clear
struct SetValue             {std::size_t pos; int v;};                 // SetValue(⟦pos⟧, v)
struct MoveAssign           {std::size_t src;};                        // Steal(⟦src⟧); src: Clear
struct MoveConstruct        {std::size_t src;};                        // Clear (dtor); Init /\ Steal(⟦src⟧); src: Clear
struct CopyAssign           {std::size_t src;};                        // Assign(⟦src⟧), src may be l
struct ConvertingAssign     {std::vector<int> vals;};                  // Assign(vals), from a list<long>
struct CopyConstruct        {std::size_t src;};                        // Clear (dtor); Init /\ PushRangeFront(⟦src⟧)
struct RangeConstruct       {std::vector<int> vals;};                  // Clear (dtor); Init /\ PushRangeFront(vals)
struct Compare              {std::size_t other;};                      // CompareThreeWay(⟦l⟧, ⟦other⟧)
struct Swap                 {std::size_t other;};                      // not in the spec: exchanges both lists

using Op = std::variant<PushFront, PushRangeFront, PushRangeFrontFrom, InsertAfter,
  InsertRangeAfter, InsertRangeAfterFrom, EraseAfter, EraseRangeAfter, PopFront,
  Reverse, Clear, SetValue, MoveAssign, MoveConstruct, CopyAssign, ConvertingAssign,
  CopyConstruct, RangeConstruct, Compare, Swap>;

struct Step {
  std::size_t slot; // target list
  Op op;
};

///////////////////////////////////////////////////////////////////////////////
// Results (the spec's `result` variable)
///////////////////////////////////////////////////////////////////////////////

struct None {friend bool operator==(None, None) = default;};
struct Addr {const void* p; friend bool operator==(Addr, Addr) = default;};
struct Val  {int v; friend bool operator==(Val, Val) = default;};
// Sign of <=>, together with the results of == and < which must agree with it.
struct Cmp  {int three_way; bool eq; bool lt; friend bool operator==(Cmp, Cmp) = default;};

using Result = std::variant<None, Addr, Val, Cmp>;

inline Cmp make_cmp(int three_way) {return {three_way, three_way == 0, three_way < 0};}

inline int sign(std::strong_ordering o) {return o < 0 ? -1 : (o > 0 ? 1 : 0);}

///////////////////////////////////////////////////////////////////////////////
// Helpers
///////////////////////////////////////////////////////////////////////////////

// ⟦it⟧
template<typename L, typename It>
const void* addr_of(L const& l, It it) {return it == l.end() ? nullptr : &*it;}

template<typename L>
auto iter_at(L& l, std::size_t pos) {return std::next(l.begin(), static_cast<std::ptrdiff_t>(pos));}

template<typename L>
std::vector<int> values(L const& l) {return {l.begin(), l.end()};}

inline Lens lengths(Slots const& slots) {
  Lens lens{};
  for (std::size_t i = 0; i < kSlots; ++i) {
    lens[i] = static_cast<std::size_t>(std::ranges::distance(slots[i]));
  }
  return lens;
}

///////////////////////////////////////////////////////////////////////////////
// Preconditions
///////////////////////////////////////////////////////////////////////////////

// Length of the target after the step, used to bound list sizes.
inline std::size_t length_after(Lens const& lens, Step const& s) {
  std::size_t const len = lens[s.slot];
  return std::visit(overloads{
    [&](one_of<PushFront, InsertAfter> auto const&) {return len + 1;},
    [&](one_of<PushRangeFront, InsertRangeAfter> auto const& op) {return len + op.vals.size();},
    [&](one_of<PushRangeFrontFrom, InsertRangeAfterFrom> auto const& op) {return len + lens[op.src];},
    [&](one_of<ConvertingAssign, RangeConstruct> auto const& op) {return op.vals.size();},
    [&](one_of<MoveAssign, MoveConstruct, CopyAssign, CopyConstruct> auto const& op) {return lens[op.src];},
    [&](Swap const& op) {return lens[op.other];},
    [&](auto const&) {return len;},
  }, s.op);
}

// Enabling condition of the spec action (the C++ precondition), plus a bound
// on the length of the target.
inline bool enabled(Lens const& lens, Step const& s, std::size_t max_len) {
  std::size_t const len = lens[s.slot];
  bool const ok = std::visit(overloads{
    // addr \in _Addrs(l) /\ addr /= End(l)
    [&](one_of<InsertAfter, InsertRangeAfter, InsertRangeAfterFrom, EraseAfter, SetValue> auto const& op) {
      return op.pos < len;
    },
    // _IndexOf(l, begin) < _IndexOf(l, end)
    [&](EraseRangeAfter const& op) {return op.b < op.e && op.e <= len;},
    // Steal: _Addrs(src) \intersect _Addrs(l) = {NullAddr}, i.e. another list
    [&](one_of<MoveAssign, MoveConstruct, CopyConstruct> auto const& op) {return op.src != s.slot;},
    [](auto const&) {return true;},
  }, s.op);
  return ok && length_after(lens, s) <= max_len;
}

///////////////////////////////////////////////////////////////////////////////
// Execution on sl::list
///////////////////////////////////////////////////////////////////////////////

// Precondition: enabled(lengths(slots), s, ...).
// May throw if an allocation fails (see AllocState::fail_in).
inline Result apply(Slots& slots, Step const& s) {
  List& l = slots[s.slot];
  return std::visit(overloads{
    [&](PushFront const& op) -> Result {
      return Addr{addr_of(l, l.push_front(op.v))};
    },
    [&](PushRangeFront const& op) -> Result {
      return Addr{addr_of(l, l.push_range_front(op.vals))};
    },
    [&](PushRangeFrontFrom const& op) -> Result {
      return Addr{addr_of(l, l.push_range_front(slots[op.src]))};
    },
    [&](InsertAfter const& op) -> Result {
      return Addr{addr_of(l, l.insert_after(iter_at(l, op.pos), op.v))};
    },
    [&](InsertRangeAfter const& op) -> Result {
      return Addr{addr_of(l, l.insert_range_after(iter_at(l, op.pos), op.vals))};
    },
    [&](InsertRangeAfterFrom const& op) -> Result {
      return Addr{addr_of(l, l.insert_range_after(iter_at(l, op.pos), slots[op.src]))};
    },
    [&](EraseAfter const& op) -> Result {
      return Addr{addr_of(l, l.erase_after(iter_at(l, op.pos)))};
    },
    [&](EraseRangeAfter const& op) -> Result {
      return Addr{addr_of(l, l.erase_range_after(iter_at(l, op.b), iter_at(l, op.e)))};
    },
    [&](PopFront const&) -> Result {
      std::optional<int> v = l.pop_front();
      return v ? Result{Val{*v}} : Result{None{}};
    },
    [&](Reverse const&) -> Result {
      l.reverse();
      return None{};
    },
    [&](Clear const&) -> Result {
      l.clear();
      return None{};
    },
    [&](SetValue const& op) -> Result {
      *iter_at(l, op.pos) = op.v;
      return None{};
    },
    [&](MoveAssign const& op) -> Result {
      l = std::move(slots[op.src]);
      return None{};
    },
    [&](MoveConstruct const& op) -> Result {
      std::destroy_at(&l);
      std::construct_at(&l, std::move(slots[op.src])); // noexcept
      return None{};
    },
    [&](CopyAssign const& op) -> Result {
      l = slots[op.src];
      return None{};
    },
    [&](ConvertingAssign const& op) -> Result {
      sl::list<long> const src(std::from_range, op.vals);
      l = src;
      return None{};
    },
    [&](CopyConstruct const& op) -> Result {
      // Build first, so that a throwing constructor leaves the slot alive.
      List tmp(slots[op.src]);
      std::destroy_at(&l);
      std::construct_at(&l, std::move(tmp));
      return None{};
    },
    [&](RangeConstruct const& op) -> Result {
      List tmp(std::from_range, op.vals, l.get_allocator());
      std::destroy_at(&l);
      std::construct_at(&l, std::move(tmp));
      return None{};
    },
    [&](Compare const& op) -> Result {
      List const& a = l;
      List const& b = slots[op.other];
      return Cmp{sign(a <=> b), a == b, a < b};
    },
    [&](Swap const& op) -> Result {
      swap(l, slots[op.other]);
      return None{};
    },
  }, s.op);
}

///////////////////////////////////////////////////////////////////////////////
// Decoding a byte stream into steps (fuzz inputs, or random bytes)
///////////////////////////////////////////////////////////////////////////////

// Source: has `std::uint8_t byte()`.
// Positions are drawn so that most steps are enabled; enabled() still filters.
template<typename Source>
Step decode_step(Source& src, Lens const& lens) {
  auto pick = [&](std::size_t n) {return n == 0 ? std::size_t{0} : src.byte() % n;};
  auto value = [&] {return static_cast<int>(src.byte() % kValues);};
  auto values = [&] {
    std::vector<int> vals(pick(5));
    for (int& v : vals) v = value();
    return vals;
  };
  Step s{pick(kSlots), PopFront{}};
  std::size_t const len = lens[s.slot];
  auto node = [&] {return pick(len);};  // a node (not end), if any
  auto slot = [&] {return pick(kSlots);};
  switch (src.byte() % std::variant_size_v<Op>) {
    case 0:  s.op = PushFront{value()}; break;
    case 1:  s.op = PushRangeFront{values()}; break;
    case 2:  s.op = PushRangeFrontFrom{slot()}; break;
    case 3:  {auto p = node(); s.op = InsertAfter{p, value()}; break;}
    case 4:  {auto p = node(); s.op = InsertRangeAfter{p, values()}; break;}
    case 5:  {auto p = node(); s.op = InsertRangeAfterFrom{p, slot()}; break;}
    case 6:  s.op = EraseAfter{node()}; break;
    case 7:  {auto b = node(); s.op = EraseRangeAfter{b, b + 1 + pick(len > b ? len - b : 1)}; break;}
    case 8:  s.op = PopFront{}; break;
    case 9:  s.op = Reverse{}; break;
    case 10: s.op = Clear{}; break;
    case 11: {auto p = node(); s.op = SetValue{p, value()}; break;}
    case 12: s.op = MoveAssign{slot()}; break;
    case 13: s.op = MoveConstruct{slot()}; break;
    case 14: s.op = CopyAssign{slot()}; break;
    case 15: s.op = ConvertingAssign{values()}; break;
    case 16: s.op = CopyConstruct{slot()}; break;
    case 17: s.op = RangeConstruct{values()}; break;
    case 18: s.op = Compare{slot()}; break;
    default: s.op = Swap{slot()}; break;
  }
  return s;
}

///////////////////////////////////////////////////////////////////////////////
// Printing, in spec notation: #k is the address of the node at position k of
// the target list, before the step (#len being end).
///////////////////////////////////////////////////////////////////////////////

inline std::ostream& operator<<(std::ostream& os, std::vector<int> const& v) {
  os << "<<";
  for (std::size_t i = 0; i < v.size(); ++i) os << (i ? ", " : "") << v[i];
  return os << ">>";
}

inline std::ostream& operator<<(std::ostream& os, Step const& s) {
  os << "l" << s.slot << ": ";
  std::visit(overloads{
    [&](PushFront const& op) {os << "PushFront(" << op.v << ")";},
    [&](PushRangeFront const& op) {os << "PushRangeFront(" << op.vals << ")";},
    [&](PushRangeFrontFrom const& op) {os << "PushRangeFront(l" << op.src << ")";},
    [&](InsertAfter const& op) {os << "InsertAfter(#" << op.pos << ", " << op.v << ")";},
    [&](InsertRangeAfter const& op) {os << "InsertRangeAfter(#" << op.pos << ", " << op.vals << ")";},
    [&](InsertRangeAfterFrom const& op) {os << "InsertRangeAfter(#" << op.pos << ", l" << op.src << ")";},
    [&](EraseAfter const& op) {os << "EraseAfter(#" << op.pos << ")";},
    [&](EraseRangeAfter const& op) {os << "EraseRangeAfter(#" << op.b << ", #" << op.e << ")";},
    [&](PopFront const&) {os << "PopFront";},
    [&](Reverse const&) {os << "Reverse";},
    [&](Clear const&) {os << "Clear";},
    [&](SetValue const& op) {os << "SetValue(#" << op.pos << ", " << op.v << ")";},
    [&](MoveAssign const& op) {os << "Steal(l" << op.src << ") [move assign]";},
    [&](MoveConstruct const& op) {os << "Steal(l" << op.src << ") [move construct]";},
    [&](CopyAssign const& op) {os << "Assign(l" << op.src << ")";},
    [&](ConvertingAssign const& op) {os << "Assign(" << op.vals << ") [from list<long>]";},
    [&](CopyConstruct const& op) {os << "PushRangeFront(l" << op.src << ") [copy construct]";},
    [&](RangeConstruct const& op) {os << "PushRangeFront(" << op.vals << ") [range construct]";},
    [&](Compare const& op) {os << "CompareThreeWay(l" << s.slot << ", l" << op.other << ")";},
    [&](Swap const& op) {os << "swap(l" << s.slot << ", l" << op.other << ")";},
  }, s.op);
  return os;
}

inline std::ostream& operator<<(std::ostream& os, Result const& r) {
  std::visit(overloads{
    [&](None) {os << "none";},
    [&](Addr x) {os << "addr " << x.p;},
    [&](Val x) {os << "value " << x.v;},
    [&](Cmp x) {os << "cmp " << x.three_way << " (== " << x.eq << ", < " << x.lt << ")";},
  }, r);
  return os;
}

} // namespace sllist_ops
