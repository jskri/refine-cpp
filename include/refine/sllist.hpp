#pragma once
#include <algorithm>
#include <cassert>
#include <compare>
#include <cstddef>
#include <initializer_list>
#include <iterator>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>
#include "algorithm.hpp"
#include "concept.hpp"

// Implementation of singly-linked lists.
//
// The philosophy is to respect the data structure as much as possible in the API.
// For instance, there is no "before begin" iterator because such a position does
// not naturally exist in a singly-linked list. The node type is also not hidden,
// since it is a part of the mental model the user must have to correctly use
// this data structure. As a consequence, the allocator is required to allocate
// *nodes of T*, not T (the element type). Knowing the node size allows one to
// optimize the allocation scheme. Since there is no rebind mechanism, T cannot
// be passed an allocator. You must simply design an allocator for the node type
// as a whole.
//
// Specification can be found at models/sllist/main.tla
// Linking with the spec is done through "spec: " comments.
//
// In spec comments, ⟦_⟧ is a semantic function that maps C++ constructs to TLA+.
// In particular:
// - for any list l, ⟦l⟧ maps it to the corresponding list of values (indexed
//   from 0).
// - for any non-list range r, ⟦r⟧ maps it to the corresponding TLA+ sequence of
//   values (indexed from 1).
// - for any iterator it, ⟦it⟧ maps it to the corresponding address.

namespace rf {

// Singly linked list
namespace sl {

// The link lives in a non-template base at offset 0, so that the code that only
// walks or relinks nodes does not depend on T.
struct node_base {
  node_base* next;
};

template<typename T>
struct node : node_base {
  T value;
};

template<typename T, typename Allocator = std::allocator<node<T>>> class list;
struct linker;

namespace detail {
  // Only valid if p is null or points to the node_base of a node<T>.
  template<typename T>
  constexpr node<T>* as_node(node_base* p) noexcept {
    return static_cast<node<T>*>(p);
  }

  // Iterator over the links of a chain, independent of the element type.
  struct link_iter {
    node_base* p = nullptr;
    using difference_type = std::ptrdiff_t;
    using value_type = node_base;
    constexpr node_base& operator*() const {assert(p != nullptr); return *p;}
    constexpr link_iter& operator++() {assert(p != nullptr); p = p->next; return *this;}
    constexpr link_iter operator++(int) {link_iter old = *this; ++*this; return old;}
    constexpr bool operator==(link_iter const&) const = default;
  };
  static_assert(std::forward_iterator<link_iter>);

  // Model forward_linker<link_iter>.
  struct base_linker {
    constexpr link_iter operator()(link_iter i, link_iter j) const noexcept {
      assert(i.p != nullptr);
      return { std::exchange(i.p->next, j.p) };
    }
  };
  static_assert(forward_linker<base_linker, link_iter>);

  template<typename T, typename Derived>
  class iter_base {
  protected:
    node_base* p = nullptr; // NOLINT(cppcoreguidelines-non-private-member-variables-in-classes)
  public:
    using iterator_concept = std::forward_iterator_tag;
    using difference_type = std::ptrdiff_t;
    using value_type = T;
    iter_base() = default;
    constexpr Derived& operator++() {assert(p != nullptr); p = p->next; return static_cast<Derived&>(*this);}
    constexpr Derived operator++(int) {Derived old = static_cast<Derived&>(*this); ++*this; return old;}
    constexpr bool operator==(iter_base const&) const = default;
  };
} // namespace detail

template<typename T>
struct const_iter : public detail::iter_base<T, const_iter<T>> {
  const_iter() = default;
  constexpr const_iter(node<T>* n) {this->p = n;}
  constexpr T const& operator*() const {assert(this->p != nullptr); return detail::as_node<T>(this->p)->value;}
  constexpr T const* operator->() const {return std::addressof(**this);}
  template<typename U, typename A> friend class list;
  friend struct linker;
};

template<typename T>
struct iter : public detail::iter_base<T, iter<T>> {
  iter() = default;
  constexpr iter(node<T>* n) {this->p = n;}
  constexpr T& operator*() const {assert(this->p != nullptr); return detail::as_node<T>(this->p)->value;}
  constexpr T* operator->() const {return std::addressof(**this);}
  // NOLINTNEXTLINE(google-explicit-constructor)
  constexpr operator const_iter<T>() const {return {detail::as_node<T>(this->p)};}
  template<typename U, typename A> friend class list;
  friend struct linker;
};

static_assert(std::forward_iterator<iter<int>>);
static_assert(std::forward_iterator<const_iter<int>>);

// Model forward_linker<iter<T>> for any T.
struct linker {
  template<typename T>
  constexpr iter<T> operator()(iter<T> i, iter<T> j) const noexcept {
    return { detail::as_node<T>(detail::base_linker{}({i.p}, {j.p}).p) };
  }
};

template<typename T, typename Allocator>
class list {
private:
  using alloc_traits = std::allocator_traits<Allocator>;

  node_base* head_ = nullptr;
  [[no_unique_address]] Allocator alloc_;

  static constexpr node<T>* as_node(node_base* p) noexcept {return detail::as_node<T>(p);}

  template<std::convertible_to<T> U>
  constexpr node<T>* new_node(U&& u, node_base* next);

  constexpr void delete_node(node<T>* p);

  template<std::convertible_to<T> U, typename A2>
  constexpr void assign(list<U, A2> const& l);
public:
  using value_type = T;
  using iterator = iter<T>;
  using const_iterator = const_iter<T>;

  /// spec: Init
  constexpr list() = default;

  /// spec: Init
  constexpr explicit list(Allocator const& a) noexcept : alloc_(a) {}

  /// spec: Init /\ PushRangeFront(⟦l⟧)
  constexpr list(list const& l);

  /// spec: Init /\ PushRangeFront(⟦l⟧)
  constexpr list(list const& l, Allocator const& a);

  /// spec: Init /\ PushRangeFront(⟦l⟧)
  template<std::convertible_to<T> U, typename A2>
  explicit constexpr list(const list<U, A2>& l)    {push_range_front(l);}

  /// spec: Init /\ Steal(⟦l⟧); l: Clear (l becomes empty)
  constexpr list(list&& l) noexcept;

  /// spec: Init /\ PushRangeFront(⟦l⟧)
  template<std::convertible_to<T> U>
  constexpr list(std::initializer_list<U> l, Allocator a = Allocator());

  /// spec: Init /\ PushRangeFront(⟦r⟧)
  template<std::ranges::range R>
    requires std::convertible_to<std::ranges::range_value_t<R>, T>
  constexpr list(std::from_range_t, R&& r, Allocator a = Allocator());

  /// spec: Clear
  constexpr ~list() noexcept;

  /// spec: Assign(⟦l⟧), or Clear; PushRangeFront(⟦l⟧) if l's allocator
  /// propagates on copy assignment and differs from ours (no node reuse).
  constexpr list& operator=(list const& l);

  /// spec: Assign(⟦l⟧)
  template<std::convertible_to<T> U, typename A2>
  constexpr list& operator=(list<U, A2> const& l);

  /// spec: Steal(⟦l⟧); l: Clear (l becomes empty)
  constexpr list& operator=(list&& l) noexcept;

  [[nodiscard]] constexpr Allocator get_allocator() const noexcept {return alloc_;}

  /// spec: PushFront(⟦v⟧)
  constexpr iterator push_front(T v);

  /// spec: PushRangeFront(⟦r⟧)
  template<std::ranges::range R>
    requires std::convertible_to<std::ranges::range_value_t<R>, T>
  constexpr iterator push_range_front(R&& r);

  /// spec: PopFront
  /// The empty list case is here valid and returns an empty optional.
  constexpr std::optional<T> pop_front();

  /// spec: InsertAfter(⟦it⟧, ⟦v⟧)
  constexpr iterator insert_after(iterator it, T v);

  /// spec: InsertRangeAfter(⟦it⟧, ⟦r⟧)
  template<std::ranges::range R>
    requires std::convertible_to<std::ranges::range_value_t<R>, T>
  constexpr iterator insert_range_after(iterator it, R&& r);

  /// spec: EraseAfter(⟦it⟧)
  constexpr iterator erase_after(iterator it) noexcept;

  /// spec: EraseRangeAfter(⟦b⟧, ⟦e⟧)
  constexpr iterator erase_range_after(iterator b, iterator e) noexcept;

  /// spec: SpliceAfter(⟦it⟧, ⟦src⟧, ⟦b⟧, ⟦e⟧); src: EraseRangeAfter(⟦b⟧, ⟦e⟧) without deallocation
  /// Moves the nodes strictly between b and e (iterators of src) after it.
  /// precondition: this allocator and src's allocator must be equal
  /// src may be *this, which goes beyond the spec (it requires distinct lists): it == b is
  /// then a no-op (as in std::forward_list), and it must not be in (b, e) (checked by assert).
  constexpr void splice_after(iterator it, list& src, iterator b, iterator e) noexcept;

  /// spec: Clear
  constexpr void clear() noexcept;

  /// spec: Empty(⟦*this⟧)
  [[nodiscard]] constexpr bool empty() const noexcept {return head_ == nullptr;}

  /// spec: Reverse
  constexpr void reverse() noexcept;

  /// spec: Begin(⟦*this⟧)
  [[nodiscard]] constexpr iterator begin() noexcept              {return {as_node(head_)};}
  [[nodiscard]] constexpr const_iterator begin() const noexcept  {return {as_node(head_)};}
  [[nodiscard]] constexpr const_iterator cbegin() const noexcept {return {as_node(head_)};}

  /// spec: End(⟦*this⟧)
  [[nodiscard]] constexpr iterator end() noexcept                {return {nullptr};}
  [[nodiscard]] constexpr const_iterator end() const noexcept    {return {nullptr};}
  [[nodiscard]] constexpr const_iterator cend() const noexcept   {return {nullptr};}

  /// spec: CompareThreeWay(⟦*this⟧, ⟦l⟧) = 0
  template<std::equality_comparable_with<T> U, typename A2>
  [[nodiscard]] constexpr bool operator==(list<U, A2> const& l) const;

  /// spec: CompareThreeWay(⟦*this⟧, ⟦l⟧) = -1
  template<typename U, typename A2>
    requires less_than_comparable<T, U> && less_than_comparable<U, T>
  [[nodiscard]] constexpr auto operator<(list<U, A2> const& l) const;

  /// spec: CompareThreeWay(⟦*this⟧, ⟦l⟧)
  template<std::three_way_comparable_with<T> U, typename A2>
  [[nodiscard]] constexpr auto operator<=>(list<U, A2> const& l) const;

  /// precondition: allocators propagate on swap or compare equal
  constexpr void swap(list& l) noexcept;

  constexpr friend void swap(list& l1, list& l2) noexcept {l1.swap(l2);}
};

///////////////////////////////////////////////////////////////////////////////
// list<T, A> deduction guides
///////////////////////////////////////////////////////////////////////////////

template<std::ranges::input_range R, typename Allocator = std::allocator<node<std::ranges::range_value_t<R>>>>
list(std::from_range_t, R&& r, Allocator a = Allocator())
  -> list<std::ranges::range_value_t<R>, Allocator>;

template<typename T, typename Allocator = std::allocator<node<T>>>
list(std::initializer_list<T> l, Allocator a = Allocator())
  -> list<T, Allocator>;

///////////////////////////////////////////////////////////////////////////////
// list<T, A> implementation
///////////////////////////////////////////////////////////////////////////////

template<typename T, typename A>
template<std::convertible_to<T> U>
constexpr node<T>* list<T, A>::new_node(U&& u, node_base* next) {
  node<T>* p = alloc_traits::allocate(alloc_, 1);
  try {
    alloc_traits::construct(alloc_, std::to_address(p), node_base{next}, std::forward<U>(u));
  } catch (...) {
    alloc_traits::deallocate(alloc_, p, 1);
    throw;
  }
  return p;
}

template<typename T, typename A>
constexpr void list<T, A>::delete_node(node<T>* p) {
  alloc_traits::destroy(alloc_, std::to_address(p));
  alloc_traits::deallocate(alloc_, p, 1);
}

template<typename T, typename A>
constexpr list<T, A>::list(list const& l)
  : alloc_(alloc_traits::select_on_container_copy_construction(l.alloc_))
{
  push_range_front(l);
}

template<typename T, typename A>
constexpr list<T, A>::list(list const& l, A const& a) : alloc_(a) {
  push_range_front(l);
}

template<typename T, typename A>
constexpr list<T, A>::list(list&& l) noexcept
  : alloc_(std::move(l.alloc_))
{
  std::swap(head_, l.head_);
}

template<typename T, typename A>
template<std::convertible_to<T> U>
constexpr list<T, A>::list(std::initializer_list<U> l, A a)
  : alloc_(std::move(a))
{
  push_range_front(l);
}

/// Insert a value at the head of the list.
/// Example (l = {2, 4, 1}):
///   l.push_front(9); // l = {9, 2, 4, 1}
template<typename T, typename A>
constexpr list<T, A>::iterator list<T, A>::push_front(T v) {
  node<T>* p = new_node(std::move(v), head_);
  head_ = p;
  return {p};
}

template<typename T, typename A>
template<std::ranges::range R>
  requires std::convertible_to<std::ranges::range_value_t<R>, T>
constexpr list<T, A>::list(std::from_range_t, R&& r, A a)
  : alloc_(std::move(a))
{
  push_range_front(std::forward<R>(r));
}

template<typename T, typename A>
constexpr list<T, A>::~list() noexcept {
  static_assert(std::is_nothrow_destructible_v<T>,
    "rf::sl::list requires T to have a non-throwing destructor");
  clear();
}

template<typename T, typename A>
template<std::convertible_to<T> U, typename A2>
constexpr void list<T, A>::assign(list<U, A2> const& l) {
  auto [i2, e2] = std::make_pair(l.begin(), l.end());
  if (i2 == e2) {
    clear(); // assigning an empty range
    return;
  }
  auto [i1, e1] = std::make_pair(begin(), end());
  auto last1 = i1;
  for (; i1 != e1 && i2 != e2; ++i1, ++i2) { // assign as much as possible to existing nodes
    *i1 = *i2;
    last1 = i1;
  }
  if (i1 == e1) { // add remaining values, or trim
    // `this` was shorter than or same length as l -> push remaining elements
    if (last1 == e1) {
      push_range_front(std::ranges::subrange(i2, e2));
    } else {
      insert_range_after(last1, std::ranges::subrange(i2, e2));
    }
  } else {
    // this was longer than l -> trim remaining elements
    erase_range_after(last1, e1);
  }
}

/// No strong exception guarantee: if an assignment throws, the list will be
/// valid but in a partially assigned state.
template<typename T, typename A>
constexpr list<T, A>& list<T, A>::operator=(list const& l) {
  if (&l == this) return *this;
  if constexpr (alloc_traits::propagate_on_container_copy_assignment::value) {
    if (!alloc_traits::is_always_equal::value && alloc_ != l.alloc_) {
      clear(); // our nodes can't be reused: they must be freed by the allocator that allocated them
    }
    alloc_ = l.alloc_;
  }
  assign(l);
  return *this;
}

/// No strong exception guarantee: if an assignment throws, the list will be
/// valid but in a partially assigned state.
template<typename T, typename A>
template<std::convertible_to<T> U, typename A2>
constexpr list<T, A>& list<T, A>::operator=(list<U, A2> const& l) {
  assign(l);
  return *this;
}

template<typename T, typename A>
constexpr list<T, A>& list<T, A>::operator=(list&& l) noexcept {
  static_assert(alloc_traits::propagate_on_container_move_assignment::value ||
    alloc_traits::is_always_equal::value,
    "rf::sl::list move assignment steals nodes, so the allocator must propagate or always compare equal");
  if (&l == this) return *this;
  clear(); // free our nodes with the allocator that allocated them
  if constexpr (alloc_traits::propagate_on_container_move_assignment::value) {
    alloc_ = std::move(l.alloc_);
  }
  head_ = std::exchange(l.head_, nullptr);
  return *this;
}

/// strong exception guarantee
template<typename T, typename A>
template<std::ranges::range R>
  requires std::convertible_to<std::ranges::range_value_t<R>, T>
constexpr list<T, A>::iterator list<T, A>::push_range_front(R&& r) {
  node<T>* last = nullptr;
  node<T>* first = nullptr;
  try {
    for (auto&& t : std::forward<R>(r)) {
      node<T>* p = new_node(std::forward<decltype(t)>(t), nullptr); // can throw
      if (last == nullptr) {
        first = p;
        last = first;
      } else {
        last->next = p;
        last = p;
      }
    }
  } catch (...) {
    while (first != nullptr) {
      node<T>* next = as_node(first->next);
      delete_node(first);
      first = next; // NOLINT(cppcoreguidelines-owning-memory)
    }
    throw;
  }
  if (first == nullptr) return begin();
  if (! empty()) {
    last->next = head_;
  }
  head_ = first;
  return {last};
}

/// strong exception guarantee if T is nothrow move constructible or copyable
template<typename T, typename A>
constexpr std::optional<T> list<T, A>::pop_front() {
  if (empty()) return std::nullopt;
  std::optional<T> result = std::move_if_noexcept(as_node(head_)->value);
  node_base* old_head = std::exchange(head_, head_->next);
  delete_node(as_node(old_head));
  return result;
}

/// Insert `t` after `it` and return an iterator on `t`.
/// Example:
///   // l == {7, 4, 8, 2}, it points on 4
///   it = l.insert_after(it, 1); // {7, 4, 1, 8, 2}, it on 1
///   it = l.insert_after(it, 9); // {7, 4, 1, 9, 8, 2}, it on 9
/// strong exception guarantee
template<typename T, typename A>
constexpr list<T, A>::iterator list<T, A>::insert_after(iterator it, T v) {
  assert(it != end());
  node<T>* p = new_node(std::move(v), it.p->next);
  it.p->next = p;
  return {p};
}

/// Insert range `r` after `it` and return an iterator on the last inserted value,
/// or on `it` if `r` is empty.
/// Example:
///   // l == {7, 4, 8, 2}, it points on 4
///   it = l.insert_range_after(it, std::vector{1, 9, 3}); // {7, 4, 1, 9, 3, 8, 2}, it on 3
template<typename T, typename A>
template<std::ranges::range R>
  requires std::convertible_to<std::ranges::range_value_t<R>, T>
constexpr list<T, A>::iterator list<T, A>::insert_range_after(iterator it, R&& r) {
  assert(it != end());
  list l(alloc_);
  iterator last = l.push_range_front(std::forward<R>(r));
  if (last == l.end()) {
    return it; // inserted range was empty
  }
  iterator it2 = std::next(it);
  linker const link;
  // The following is exception-safe because link() is noexcept.
  link(it, l.begin());
  link(last, it2);
  l.head_ = nullptr; // release ownership
  return last;
}

/// Example (l = {3, 67, 8}, it on 3):
///   auto r = l.erase_after(it); // l = {3, 8}, it still on 3, r on 8
/// nothrow
template<typename T, typename A>
constexpr list<T, A>::iterator list<T, A>::erase_after(iterator it) noexcept {
  assert(it != end());
  // If last, nothing to do.
  if (std::next(it) == end()) {
    return end();
  }
  node_base* old_next = it.p->next;
  node_base* old_next_next = old_next->next;
  delete_node(as_node(old_next));
  it.p->next = old_next_next;
  return {as_node(old_next_next)};
}

/// precondition: b is strictly before e
/// Warning: erase_range_after(it, it) is undefined.
/// Warning: erase_range_after(l.begin(), l.end()) is undefined if l is empty.
/// nothrow
template<typename T, typename A>
constexpr list<T, A>::iterator list<T, A>::erase_range_after(iterator b, iterator e) noexcept {
  assert(b != end());
  assert(b != e);
  const_iterator i = b;
  ++i;
  if (i == e) return e;
  do {
    i = erase_after(b);
  } while (i != e);
  return e;
}

template<typename T, typename A>
constexpr void list<T, A>::splice_after(iterator it, [[maybe_unused]] list& src, iterator b, iterator e) noexcept {
  assert(it != end());
  assert(b != src.end());
  assert(b != e);
  assert(alloc_traits::is_always_equal::value || alloc_ == src.alloc_);
  if (it == b) return; // same list: (b, e) already follows it
  auto b2 = std::next(b);
  if (b2 == e) return; // empty range
  // l: last node of (b, e), which must not contain it
  auto l = b2;
  assert(it != l);
  for (auto i = std::next(l); i != e; ++i) {
    assert(it != i);
    l = i;
  }
  auto l2 = std::next(l);
  auto it2 = std::next(it);
  linker link;
  link(it, b2);
  link(l, it2);
  link(b, l2);
}

template<typename T, typename A>
constexpr void list<T, A>::clear() noexcept {
  iterator i = begin();
  while (i != end()) {
    iterator j = i;
    ++i;
    delete_node(as_node(j.p));
  }
  head_ = nullptr;
}

template<typename T, typename A>
constexpr void list<T, A>::reverse() noexcept {
  head_ = rf::reverse(detail::link_iter{head_}, detail::link_iter{}, detail::base_linker{}).p;
}

/// strong exception guarantee
template<typename T, typename A>
template<std::equality_comparable_with<T> U, typename A2>
constexpr bool list<T, A>::operator==(list<U, A2> const& l) const {
  const_iterator it1 = begin();
  auto it2 = l.begin(); // list<U, A2>::const_iterator
  for (; it1 != cend() && it2 != l.cend(); ++it1, ++it2) {
    if (*it1 != *it2) return false;
  }
  return it1 == cend() && it2 == l.cend();
}

template<typename T, typename A>
template<typename U, typename A2>
  requires less_than_comparable<T, U> && less_than_comparable<U, T>
constexpr auto list<T, A>::operator<(list<U, A2> const& l) const {
  return std::lexicographical_compare(begin(), end(), l.begin(), l.end());
}

/// strong exception guarantee
template<typename T, typename A>
template<std::three_way_comparable_with<T> U, typename A2>
constexpr auto list<T, A>::operator<=>(list<U, A2> const& l) const {
  return std::lexicographical_compare_three_way(begin(), end(), l.begin(), l.end());
}

template<typename T, typename A>
constexpr void list<T, A>::swap(list& l) noexcept {
  if constexpr (alloc_traits::propagate_on_container_swap::value) {
    using std::swap;
    swap(alloc_, l.alloc_);
  } else {
    assert(alloc_traits::is_always_equal::value || alloc_ == l.alloc_);
  }
  std::swap(head_, l.head_);
}

} // namespace sl

} // namespace rf
