Note: LLM-generated file

# Refinement proof: `merge_sort_stack` implements `sort`

This document argues informally that `merge_sort_stack(b, e, bbuf, ebuf, less)`
in `include/refine/merge_sort.hpp` implements `sort` from
`models/sorts/Merge.v` when the buffer holds `e-b` elements, as its comment
claims. The comment gives the reason: "Same merges, in the same order, as
merge_sort, but the recursion is replaced by an explicit stack of subranges
to sort and a binary counter of sorted runs."

The proof follows that reason, in two parts:

- §1 to §3 prove the first sentence, for every buffer size: the calls that
  `merge_sort_stack` makes to the merge dispatcher `merge_buffered_impl` are
  those of `merge_sort`, with the same arguments and in the same order, and
  it does nothing else to the elements, to the buffer or to `less`
  (Lemma Q). This needs an invariant of the stack (Lemma D) and one of the
  binary counter (Lemma K);
- §4 transfers the theorem of `merge-proofs.md` §5.3 for `merge_sort`: when
  `M ≥ N`, every merge is `merge_with_buffer_indirect`, whose effect and
  comparisons are determined by the contents of the range (Lemma M1 of
  `merge-proofs.md`). So the two sorts end with the same contents and make
  the same calls to `less`.

So no new small-step machine is needed: the refinement of `merge` by
`merge_with_buffer_indirect` (`merge-proofs.md` §2 to §4) is reused as it
is. `merge_sort_stack_indirect` is discussed in §5.4.

## 0. The program and conventions

### 0.1 C++ (`include/refine/merge_sort.hpp`)

```cpp
namespace detail {

template<std::random_access_iterator I>
struct subrange_depth {
  I begin;
  I end;
  std::size_t depth;
};

template<typename I, typename J, typename Ops>
struct run_counter {
  J bbuf;
  J ebuf;
  Ops ops;
  std::vector<std::optional<std::pair<I, I>>> slots;

  void add(std::pair<I, I> run, std::size_t power) {
    if (power >= slots.size()) {
      slots.resize(power+1);
    }
    auto s = slots.begin() + static_cast<std::ptrdiff_t>(power);
    for (; s != slots.end() && s->has_value(); ++s) {
      auto const [b1, e1] = s->value();
      assert(e1 == run.first); // adjacency
      detail::merge_buffered_impl(b1, e1, run.second, bbuf, ebuf, ops);
      s->reset();
      run.first = b1;
    }
    if (s != slots.end()) {
      *s = run;
    } else {
      slots.emplace_back(run);
    }
  }

  void lshift(std::size_t n) {
    auto const old_size = static_cast<std::ptrdiff_t>(slots.size());
    slots.resize(slots.size() + n);
    std::rotate(slots.begin(), slots.begin() + old_size, slots.end());
  }

  [[nodiscard]] bool has_single_run() const {
    auto const i = std::ranges::find_if(slots, [](auto const& slot) {return slot.has_value();});
    return i != slots.end() && std::next(i) == slots.end();
  }
};

template<typename I, typename J, typename Ops>
void merge_sort_stack_impl(I b, I e, J bbuf, J ebuf, Ops ops) {
  std::stack<detail::subrange_depth<I>> to_sort;
  detail::run_counter<I, J, Ops> sorted{bbuf, ebuf, ops, {}};
  std::optional<std::size_t> max_depth;
  to_sort.push({b, e, 0});
  while (! to_sort.empty()) {
    auto const [rb, re, depth] = to_sort.top();
    to_sort.pop();
    auto const len = re - rb;
    if (len < 2) {
      if (! max_depth.has_value()) {
        max_depth = depth;
      } else if (depth > *max_depth) {
        sorted.lshift(depth - *max_depth);
        max_depth = depth;
      }
      sorted.add({rb, re}, *max_depth - depth);
    } else {
      I const mid = rb + len/2;
      to_sort.push({mid, re, depth+1});
      to_sort.push({rb, mid, depth+1});
    }
  }
  assert(sorted.has_single_run());
}

} // namespace detail

// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I, std::sized_sentinel_for<I> S,
         std::random_access_iterator J, typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_stack(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_sort_stack_impl(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops());
}
```

`merge_buffered_impl`, `top_down_merge_sort`, `merge_buffered_fn`,
`merge_ops`, `value_merge_ops`, `merge_sort` and the function objects are
those of `merge-proofs.md` §0.1. The range overload forwards to the
iterator version, and the default `less` only supplies an argument.

### 0.2 Notation

`B`, `N`, `M`, `ι`, `κ`, `x`, `x₀`, `x_f`, *live* and *dead* are those of
`merge-proofs.md` §0.3. A *slot* below is an element of the vector
`slots` of the counter, not a buffer slot. Slot `s` is *occupied* when it
holds a value.

### 0.3 Hypotheses

The hypotheses of `merge-proofs.md` §0.4: (H-range), (H-iter), (H-ref),
(H-less), (H-move), (H-buf), and, for §4, (H-size) in the form `M ≥ N`,
the one of `merge_sort`. In addition:

- **(H-alloc)** The memory allocations of `std::stack` (a `std::deque` by
  default) and `std::vector` succeed: no `std::bad_alloc` is thrown.
  Copying, assigning, moving and destroying `std::optional<std::pair<I, I>>`,
  `subrange_depth<I>` and `merge_ops` objects return normally and change no
  element.

(H-alloc) is an additional assumption: `merge_sort` uses no dynamic memory,
`merge_sort_stack` does. The second sentence follows from (H-iter) for the
iterators and from the definitions of these class templates.

## 1. The recursion tree

The *tree* `T(lo, n, d)` of a subrange `lo..lo+n` at depth `d` is the call
tree of `top_down_merge_sort`:

- if `n < 2`, it is a leaf `(lo, n, d)`;
- otherwise it is a node `(lo, n, d)` with the left child `T(lo, n/2, d+1)`
  and the right child `T(lo + n/2, n - n/2, d+1)`.

`T := T(0, N, 0)`. The *range* of a node `(lo, n, d)` is `lo..lo+n`, its
*depth* is `d`, and its *split* is `lo + n/2`. For `N ≥ 1`, every node has
`n ≥ 1`, because `n ≥ 2` gives `n/2 ≥ 1` and `n - n/2 ≥ 1`. So the leaves are
`N` nodes of length 1, which we number from left to right: leaf `ℓ_t` has
range `t..t+1`. For a node `u`, `rl(u)` is the index of its rightmost leaf,
that is `lo + n - 1`.

The list of merges of `top_down_merge_sort` is

```
MS(lo, n) := []                                               if n < 2
MS(lo, n) := MS(lo, n/2) ++ MS(lo + n/2, n - n/2) ++ [(lo, lo + n/2, lo + n)]
                                                              otherwise
```

one triple `(lo, split, lo + n)` per internal node, in post-order.

> **Lemma TDL.** A call `top_down_merge_sort(B+lo, B+lo+n, bbuf, ebuf, ops,
> merge_buffered_fn{})` calls `merge_buffered_impl(B+lo', B+mi', B+hi',
> bbuf, ebuf, ops)` once for each triple `(lo', mi', hi')` of `MS(lo, n)`,
> in that order. Apart from these calls, it reads and writes no element and
> no buffer slot, and calls no operation of `ops`.

*Proof.* Induction on `n`, following the code of `merge-proofs.md` §0.1:
`len < 2` returns at once, and otherwise `mid = b + len/2` is at position
`lo + n/2` (H-iter), the two recursive calls are made in that order, and
`merge(b, mid, e, bbuf, ebuf, ops)` is `merge_buffered_fn`, which forwards
its arguments to `merge_buffered_impl`. The rest of the code is iterator
arithmetic and copies of `ops`, which change nothing (H-iter, Lemma O of
`merge-proofs.md`). ∎

> **Lemma PO (post-order).** For `N ≥ 1`, `MS(0, N)` lists the internal
> nodes of `T` in increasing order of `rl`, and, among nodes with the same
> `rl`, in decreasing order of depth.

*Proof.* Two distinct nodes with the same `rl` both contain that leaf, so
one is a proper ancestor of the other, and their depths differ. So the
order of the statement is a strict total order on the internal nodes. We
show by induction on `n` that `MS(lo, n)` lists the internal nodes of
`T(lo, n, d)` in this order. In `MS(lo, n/2) ++ MS(lo + n/2, n - n/2) ++ [root]`,
every node of the left subtree has `rl < lo + n/2`, every node of the right
subtree has `rl ≥ lo + n/2`, and the root has the largest `rl`, `lo + n - 1`,
and the smallest depth. With the induction hypothesis on both halves, the
list is sorted. ∎

## 2. The stack

> **Lemma D (traversal).** Let `N ≥ 1`. At every evaluation of the loop
> test `! to_sort.empty()`, let `E` be the number of iterations so far whose
> popped element had `len < 2`. Then:
> 1. the elements of `to_sort`, from top to bottom, are
>    `{B+lo, B+lo+n, d}` for nodes `(lo, n, d)` of `T`, whose ranges are
>    adjacent in this order and partition `E..N`;
> 2. the iterations with `len < 2` so far have popped the leaves
>    `ℓ_0, …, ℓ_{E-1}`, in this order.
>
> The loop terminates, after `E = N` leaves, and every node of `T` is popped
> exactly once.

*Proof.* Initially the stack holds the root, `{B, B+N, 0}`, and `E = 0`.
An iteration copies the top element into `rb`, `re`, `depth` (the
structured binding declares a copy, so popping afterwards is safe) and
pops it. Let it be the node `u = (lo, n, d)`, the leftmost of the
partition, with `lo = E`. Then `len = n` (H-iter).

- If `n < 2`, `u` is a leaf, so `u = ℓ_E`. After the iteration the
  remaining elements partition `E+1..N`, and `E` becomes `E + 1`.
- Otherwise `mid` is at the split `lo + n/2`, and the code pushes the right
  child `{mid, re, d+1}`, then the left child `{rb, mid, d+1}`. The top is
  the left child, then the right child, then the rest: they partition
  `E..N` in this order.

Each node is pushed exactly when its parent is popped, and the root once,
so each node is pushed and popped once. The number of nodes in the subtrees
of the elements of the stack decreases by 1 at every iteration, so the loop
terminates. It ends with an empty stack, so the partition of `E..N` is
empty, and `E = N`. ∎

For `N = 0`, the stack holds only the root `{B, B, 0}`, which is popped in
the only iteration, with `len = 0 < 2`.

## 3. The counter of runs

### 3.1 The frontier

Fix `N ≥ 1`. After the leaves `ℓ_0, …, ℓ_{j-1}` have been processed, a
node `u` is *complete* when all its leaves are among them, that is when
`rl(u) < j`. The *frontier* `F_j` is the set of complete nodes whose parent
is not complete, or which are the root.

> **Lemma F1 (shape of the frontier).** For `1 ≤ j ≤ N`, the ranges of the
> nodes of `F_j` partition `0..j`, and their depths, from left to right,
> are strictly increasing. In particular they are pairwise distinct.

*Proof.* Every leaf `ℓ_t` with `t < j` is complete, so it has a highest
complete ancestor-or-self, which is in `F_j`. Two distinct nodes of `F_j`
are disjoint: if one contained the other, the parent of the inner one would
be a descendant-or-self of the outer one, hence complete. So the ranges
partition `0..j`.

Let `v`, `v'` be consecutive nodes of `F_j`, with `v` at the left. Neither
contains the other, so their lowest common ancestor `a` has `v` in its left
subtree `L` and `v'` in its right subtree `R`. Since
`end(v) ≤ end(L) = begin(R) ≤ begin(v') = end(v)`, `v` ends where `L` ends,
and `v'` begins where `R` begins. All the leaves of `L` are before
`end(v) ≤ j`, so `L` is complete. If `v` were a proper descendant of `L`,
its parent would be a descendant-or-self of `L`, hence complete, which is
excluded. So `v = L`, at depth `depth(a) + 1`. If `v'` were `R`, then `a`
would be complete, and `v` would not be in the frontier. So `v'` is a
proper descendant of `R`, and `depth(v') ≥ depth(a) + 2 > depth(v)`. ∎

> **Lemma F2 (one more leaf).** Let `0 ≤ j < N`. Define the chain
> `u_0 := ℓ_j`, and `u_{i+1} :=` the parent of `u_i` as long as `u_i` is a
> right child. Let `u_r` be its last node, which is the root or a left
> child. For `i < r`, let `w_i` be the left sibling of `u_i`. Then:
> 1. the nodes that become complete with `ℓ_j` are exactly `u_0, …, u_r`,
>    and `u_1, …, u_r` are the internal nodes with `rl = j`, deepest first;
> 2. for `i < r`, `w_i ∈ F_j`, `depth(w_i) = depth(u_i)`,
>    `end(w_i) = begin(u_i)`, and the merge triple of `u_{i+1}` is
>    `(begin(w_i), end(w_i), end(u_i))`. For `j = 0`, `ℓ_0` is the root or
>    a left child, so `r = 0` and there is no `w_i`;
> 3. `F_{j+1} = (F_j \ {w_0, …, w_{r-1}}) ∪ {u_r}`, with `F_0 := ∅`.

*Proof.*
1. A node becomes complete with `ℓ_j` when `rl = j`, that is when `ℓ_j` is
   its rightmost leaf. These are the ancestors-or-self of `ℓ_j` reached by
   going up from right children only: going up from a left child adds the
   right sibling's leaves, which are after `j`.
2. `w_i` is the left child of `u_{i+1}`, so its range ends at the split of
   `u_{i+1}`, which is where `u_i` begins, and `u_{i+1}`'s range is the union
   of the two. Its leaves are before `begin(u_i) ≤ j`, so it is complete.
   Its parent `u_{i+1}` contains `ℓ_j`, so it is not. Siblings have the same
   depth.
3. A node of `F_j` stays in the frontier unless its parent becomes
   complete. The parents that become complete are `u_1, …, u_r`, whose
   children are `w_{i-1}` and `u_{i-1}`, and only the `w` are in `F_j`. Of
   the new complete nodes, `u_i` for `i < r` has the complete parent
   `u_{i+1}`, and `u_r` is the root or a left child, whose parent has leaves
   after `j`. ∎

### 3.2 The invariant of the counter

> **Lemma K (counter).** Let `N ≥ 1`, and consider the state after the
> iteration that processed leaf `ℓ_{j-1}`, for `1 ≤ j ≤ N`. Let
> `D := *max_depth`. Then:
> 1. `D` is the largest depth of `ℓ_0, …, ℓ_{j-1}`. So `D ≥ depth(v)` for
>    every `v ∈ F_j`, since `v` contains one of these leaves;
> 2. for every `v ∈ F_j`, slot `D - depth(v)` holds the pair
>    `(B + begin(v), B + end(v))`, and every other slot is empty;
> 3. the last slot is occupied;
> 4. the calls to `merge_buffered_impl` made so far are, in order, those of
>    the triples of the internal nodes with `rl < j`, in the order of
>    `MS(0, N)` (Lemma PO), each with the arguments `bbuf`, `ebuf` and `ops`
>    of the counter. Both `assert` conditions evaluated so far were true.

*Proof.* Induction on `j`. Before the first leaf, `slots` is empty,
`max_depth` is empty, and no merge was made; read the statement with
`j = 0` and `F_0 = ∅` (items 1 and 3 are void). Let leaf `ℓ_j` be popped,
at depth `d` (Lemma D). The iteration does two things.

*The update of `max_depth`.* If `j = 0`, `max_depth` becomes `d`. If
`d > D`, `lshift(d - D)` runs, then `max_depth` becomes `d`. Otherwise it
stays `D`. Call the new value `D'`. It is the largest depth of
`ℓ_0, …, ℓ_j`, which is item 1 for `j + 1`. `lshift(n)` appends `n` empty
slots, and `std::rotate(begin, begin + old_size, end)` moves the old slots
`0..old_size` to `n..old_size+n` and the empty ones to `0..n`. So slot
`D - depth(v)` moves to slot `D' - depth(v)`: item 2 holds with `D'` in
place of `D`, and so does item 3, because the old last slot is still last.

*The call `add({rb, re}, P)`, with `P := D' - d`.* `P ≥ 0` by item 1. With
the notation of Lemma F2, we show that the loop of `add` makes, for
`i = 0, 1, …, r - 1`, the merge of `u_{i+1}`, and stops at `i = r`, by
induction on `i`. At the start of iteration `i`, `run` is the range of
`u_i` and `s` is slot `D' - depth(u_i)`. Initially `u_0 = ℓ_j`, the range
`{rb, re}`, at slot `P = D' - depth(ℓ_j)`. The slots still hold the nodes
of `F_j \ {w_0, …, w_{i-1}}`, at their positions.

- If `i < r`, `w_i ∈ F_j` is at slot `D' - depth(w_i) = D' - depth(u_i)`,
  which is `s` (Lemma F2.2). That slot is occupied, so the loop body runs.
  It reads `(b1, e1) = (B + begin(w_i), B + end(w_i))`. The assertion
  `e1 == run.first` is `end(w_i) = begin(u_i)`, which holds. The call
  `merge_buffered_impl(b1, e1, run.second, bbuf, ebuf, ops)` is the merge
  of `u_{i+1}` (Lemma F2.2). The slot is emptied, `run` becomes the range
  `(begin(w_i), end(u_i))` of `u_{i+1}`, and `++s` gives slot
  `D' - depth(u_i) + 1 = D' - depth(u_{i+1})`.
- If `i = r`, the slot `D' - depth(u_r)` is not occupied. Its possible
  occupants are the nodes of `F_j \ {w_0, …, w_{r-1}}`, which are, with
  `u_r`, the nodes of `F_{j+1}` (Lemma F2.3). By Lemma F1, their depths
  differ from `depth(u_r)`. So the loop stops, either at an empty slot or
  at the end of `slots`.

If the loop stopped at an empty slot, `*s = run` puts `u_r` there.
Otherwise `s` is the end, which is slot `D' - depth(u_r)`, since `s` went
through the slots one by one, and `emplace_back(run)` puts `u_r` there.
Either way, the slots hold `F_{j+1}` at the positions of item 2.

Item 3: if `add` resized `slots` to `P + 1`, slot `P` was the new last slot,
empty, so `r = 0` and `*s = run` fills it. If `add` ended with
`emplace_back`, the new last slot is occupied. Otherwise the loop did not
reach the last slot, which was occupied before `add` and was not emptied.

Item 4: the merges made by this iteration are those of `u_1, …, u_r`, the
internal nodes with `rl = j`, deepest first (Lemma F2.1). By Lemma PO, they
follow, in `MS(0, N)`, the nodes with `rl < j`. `ops`, `bbuf` and `ebuf`
are the members of the counter, copied from the arguments of
`merge_sort_stack_impl` and never changed.

`s` stays valid in the loop, because `slots` is not resized inside it, and
it is not used after `emplace_back`. ∎

The comment of `run_counter` describes the same invariant: slot `k` holds a
run of weight `2^k`, where a node at depth `d` weighs `2^(D-d)`, so the
weights add up the leaves at depth `D`. The proof only uses that weights are
powers of 2 indexed by depth, and that `lshift` doubles them all when `D`
grows. That top-down halving puts every leaf at depth `D-1` or `D`, which
the comment also says, is true (every node at depth `⌊log₂ N⌋` has length 1
or 2) but is not needed.

### 3.3 Same merges, in the same order

> **Lemma Q.** For every `N` and `M`,
> `merge_sort_stack_impl(B, B+N, bbuf, ebuf, ops)` terminates, its `assert`
> conditions are true, and it calls
> `merge_buffered_impl(B+lo', B+mi', B+hi', bbuf, ebuf, ops)` once for each
> triple of `MS(0, N)`, in that order. Apart from these calls, it reads and
> writes no element and no buffer slot, and calls no operation of `ops`.

*Proof.* If `N = 0`, the only iteration pops `{B, B, 0}` with `len = 0`,
sets `max_depth = 0`, and `add({B, B}, 0)` resizes `slots` to one empty slot
and fills it. No merge is made, which is `MS(0, 0) = []`, and
`has_single_run` is true.

If `N ≥ 1`, the loop terminates and processes `ℓ_0, …, ℓ_{N-1}` in order
(Lemma D). The internal nodes push their children and make no other call.
By Lemma K with `j = N`, the merges made are those of all the internal
nodes, in the order of `MS(0, N)`, and both assertions held. The frontier
`F_N` is `{root}`, since the root is complete. So by Lemma K.2 and K.3 the
only occupied slot is `D - 0`, and it is the last one: `has_single_run`
returns `true`.

The rest of the code works on iterators, integers, `std::optional`,
`std::pair`, `subrange_depth`, the vector and the stack, and copies `ops`,
which is a `merge_ops` of references (Lemma O of `merge-proofs.md`). By
(H-iter) and (H-alloc), none of this touches an element or a buffer slot,
and it all returns normally. ∎

Lemma Q does not use (H-size). So with any buffer, `merge_sort_stack` makes
the same calls to the dispatcher as `merge_sort`, which is the first
sentence of its comment.

## 4. Main theorem

> **Theorem.** Assume the hypotheses of `merge-proofs.md` §5.3 for
> `merge_sort`, including `M ≥ N`, and (H-alloc). Then
> `merge_sort_stack(B, e, bbuf, ebuf, less)` terminates, its final contents
> are those of `merge_sort(B, e, bbuf, ebuf, less)` on the same input, and
> its calls to `less` are those of `merge_sort`: the same number, in the
> same order, at the same positions and with the same results. So items 1
> to 5 of the theorem of `merge-proofs.md` §5.3 hold for `merge_sort_stack`
> as stated there for `merge_sort`:
> 1. **refinement:** if `N ≥ 1`, `x_f[k] = v (sort a₀) k` for `k < N`;
> 2. **comparisons:** the calls to `less` are the comparisons `Tr(a₀, N, 0)`
>    of `sort a₀`, in order, with the same results, at the positions of
>    Lemma TD.2 of `merge-proofs.md`;
> 3. **sorted**, 4. **permutation**, and 5. **frame**, with the buffer slots
>    `0..N`.

*Proof.*

- *Entry.* Both sorts build the same `value_merge_ops` from `less` and pass
  `ops.ops()` and `std::ranges::next(B, e) = B + N`. `merge_sort` calls
  `top_down_merge_sort`, and `merge_sort_stack` calls
  `merge_sort_stack_impl`. Every copy of `ops` refers to the same
  `ops.less` and `ops.move`, which computes `lt` (Lemmas O and W of
  `merge-proofs.md`).
- *Same calls.* By Lemmas TDL and Q, both make the calls
  `merge_buffered_impl(B+lo', B+mi', B+hi', bbuf, ebuf, ops)` for the
  triples of `MS(0, N)`, in the same order, and nothing else that touches
  an element, a buffer slot or `ops`. For each triple, `hi' - lo' ≤ N ≤ M`,
  so the call is `merge_with_buffer_indirect(B+lo', B+mi', B+hi', bbuf, …)`
  (Lemma B of `merge-proofs.md`).
- *Same effects.* By induction on the list of merges: before the `t`-th
  merge, both executions have the same contents of the range, all
  positions live, and the same history of `less` calls. This holds
  initially. By Lemma M1 of `merge-proofs.md`, the `t`-th merge, on
  `lo'..hi'` with live positions, leaves on `lo'..hi'` the values of
  `merge a1 a2`, where `a1`, `a2` are the views of the current contents,
  leaves the other positions of the range unchanged, makes them all live,
  and makes the `less` calls of `cmps(a1, a2)` at positions determined by
  `lo'`, `mi'` and the list. All of this is determined by the contents
  before the call. The buffer contents before the call do not matter:
  `merge_with_buffer_indirect` only reads buffer slots that it has written
  in the same call. So the property holds before the `(t+1)`-th merge.
- *Conclusion.* After the last merge, both executions have the same
  contents and the same history of `less` calls. `merge_sort` then returns,
  and `merge_sort_stack_impl` only evaluates its last assertion and
  destroys the stack and the counter (H-alloc). Items 1 to 5 are then the
  theorem of `merge-proofs.md` §5.3. The buffer slots written are those
  written by the merges, `0..N` at most. Termination is that of Lemma Q
  and of the merges (Lemma M1). ∎

## 5. Remarks

### 5.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-iter) | `len = n` and the split in Lemma D; the iterators in the slots (Lemma K); Lemma TDL |
| (H-alloc) | Lemma Q (the stack and the vector work and return normally); the exit in §4 |
| (H-size) `M ≥ N` | §4: every merge is `merge_with_buffer_indirect` (Lemma B of `merge-proofs.md`) |
| the others | through Lemma M1 and the theorem of `merge-proofs.md`, as listed in its §6.1 |

### 5.2 Smaller buffers

Lemma Q holds for every `M`, so `merge_sort_stack` and `merge_sort` always
make the same dispatcher calls. With `M < N`, the top merges go to
`merge_inplace_indirect`, and, as `merge-proofs.md` §6.5 explains, the
comparisons of `merge_sort` no longer follow `merge_impl`. The induction of
§4 would show that the two sorts still behave the same, given the analogue
of Lemma M1 for `merge_inplace_indirect` (its effect and its calls are
determined by the contents of the range). That lemma is not proved here.
Either way, `merge_sort_stack` does not refine `sort` with a smaller buffer,
exactly as `merge_sort` does not.

### 5.3 Details of the code that carry the correspondence

- **The left child is pushed last**, so it is popped first, and the leaves
  are processed from left to right (Lemma D). Pushing them in the other
  order would visit the leaves from right to left, and the counter would
  see runs that are not adjacent at their left.
- **The split is `rb + len/2`**, as in `top_down_merge_sort`. So the tree
  traversed by the stack is the call tree of `merge_sort`, and the slot
  occupant met by a new run is always its left sibling (Lemma F2.2): the
  merge of the counter has the same three iterators as the merge of the
  recursion.
- **The weight of a run depends on its depth, not on its length.** Runs of
  the same depth can have different lengths (for example 1 and 2 for
  `N = 3`), and runs of different depths can have the same length. Indexing
  the slots by length would pair runs that the recursion does not merge.
- **`lshift`** handles a leaf deeper than all the previous ones: the
  weights are relative to the deepest leaf seen so far, so they are all
  doubled when it gets deeper. The leftmost leaf, processed first, is not
  always the deepest one: for `N = 3`, it is at depth 1 and the two others
  at depth 2.
- **The merge of the counter is `merge_buffered_impl`**, the dispatcher of
  `merge_sort`, not the one of `merge_sort_left_buffer`. So the refinement
  needs `M ≥ N`, as stated in the comment.

### 5.4 `merge_sort_stack_indirect`

`merge_sort_stack_indirect` builds `merge_ops{iter_less, iter_move, …}`
from its own parameters and calls `merge_sort_stack_impl`, as
`merge_sort_indirect` does with `top_down_merge_sort`. Lemma Q does not
depend on the operations, so it makes the same dispatcher calls as
`merge_sort_indirect` with the same operations, and §4 applies once Lemmas W
and V of `merge-proofs.md` are replaced by the hypotheses of its §6.4.

**Empirical check.** With the counting and tracing operations of
`tools/sort_lab`, the full traces (comparisons and moves, with their
positions) of `merge_sort_stack_indirect` and `merge_sort_indirect`, with a
buffer of `N` elements, are identical on random inputs of every length from
0 to 69 (with and without duplicates), on lengths 127 to 129, 255 to 257
and 300, on sorted, reversed and constant inputs, and on
`data/numbers_10.txt` to `numbers_10000.txt`. Their comparison traces match
a literal Python transcription of `merge_impl` and `sort_impl`, as in
`merge-proofs.md` §6.3, and no swap is made. The counts on the data files
are those of `merge_sort` in `merge-proofs.md` §6.3:

| file | `N` | #comparison | #move |
|---|---|---|---|
| `numbers_10.txt` | 10 | 22 | 47 |
| `numbers_100.txt` | 100 | 543 | 1142 |
| `numbers_1000.txt` | 1000 | 8694 | 17975 |
| `numbers_10000.txt` | 10000 | 120105 | 245389 |
