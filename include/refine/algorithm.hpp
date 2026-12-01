#pragma once
#include <cassert>
#include "concept.hpp"

namespace rf {

/// Return the iterator before e, starting from i.
/// i must be strictly before e.
/// Example: 7(i) -> 4 -> 5 -> 9(e) -> 1 will return an iterator on 5.
template<std::forward_iterator I>
constexpr I advance_before(I i, I e) {
  assert(i != e);
  I l;
  while (i != e) {
    l = i;
    ++i;
  }
  return l;
}

/// Reverse the range [b, e) and return an iterator on the new beginning.
/// The caller should link the predecessor of b to the returned iterator.
/// Example:
///   9    -> 2(b) -> 7    -> 6    -> 4(e) becomes
///   9    -> 2    <- 7    <- 6(i)    4(e)
///           `-----------------------^
///   where i is the returned iterator.
///   Once the caller has linked the predecessor of b, i.e. 9, to i, the chain is:
///   9       2    <- 7    <- 6(i)    4(e)
///   |       `-----------------------^
///   `-----------------------^
///   Or drawn as a straight chain:
///   9    -> 6(i) -> 7    -> 2    -> 4(e)
template<std::forward_iterator I, forward_linker<I> L>
constexpr I reverse(I b, I e, L link) {
  if (b == e) return b;
  I b0 = b;
  I i = b;
  ++b;
  while (b != e) {
    I next_b = b;
    ++next_b;
    link(b, i);
    i = b;
    b = next_b;
  }
  link(b0, e);
  return i;
}

} // namespace rf
