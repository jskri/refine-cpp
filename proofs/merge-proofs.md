Note: LLM-generated file

# Refinement proof: `merge_sort` and `merge_sort_left_buffer` implement `sort`

This document argues informally that two functions of
`include/refine/merge_sort.hpp` implement `sort` from `models/sorts/Merge.v`,
under the buffer sizes their comments state:

- `merge_sort(b, e, bbuf, ebuf, less)` when the buffer holds `e-b` elements;
- `merge_sort_left_buffer(b, e, bbuf, ebuf, less)` when it holds `(e-b)/2`
  elements.

"Implements" has two parts. The final contents of `[b, e)` are those of
`sort`, and the calls to `less` are the comparisons of the model, in the same
order, on the same elements and with the same results. Both parts rest on the
claims of the comments of `merge_with_buffer` and `merge_left_buffer`, which
say that they refine `merge`. Those claims are proved first, by the method of
`shell-proofs.md`:

- §2 turns `merge` into a small-step machine;
- §3 and §4 give an abstraction function from the C++ states of each merge to
  machine configurations, and check every C++ step against it.

Unlike shell sort, the merge sort is recursive. Instead of a machine with a
call stack, §5 proves the recursion by induction on the length of the
subrange. Each recursive call and each merge is used as a procedure contract
there. §5 then combines the result with `sort_is_correct` from
`models/sorts/MergeProofs.v`, so the C++ functions inherit sortedness,
permutation and frame.

The range overloads forward to the iterator versions, so they follow. The
`_indirect` versions are discussed in §6.4. `merge_sort_stack` is covered in
`merge-stack-proofs.md`, which reuses Lemma M1 and the theorem of §5.3. The
hybrid and adaptive sorts, the parallel sort, and the merge sorts with
smaller buffers are not covered (§6.5).

## 0. The two programs and conventions

### 0.1 C++ (`include/refine/merge_sort.hpp`, `include/refine/functional.hpp`)

The two merges:

```cpp
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move>
  requires std::invocable<IterLess&, I, I> &&
         std::invocable<IterMove&, I, I> && std::invocable<IterMove&, J, I> && std::invocable<IterMove&, I, J>
void merge_with_buffer_indirect(I b, I m, I e, J bbuf, IterLess iter_less = {}, IterMove iter_move = {}) {
  I i1 = b;
  I i2 = m;
  J o = bbuf;
  while (i1 != m && i2 != e) {
    if (iter_less(i2, i1)) {
      iter_move(o, i2);
      ++i2;
    } else {
      iter_move(o, i1);
      ++i1;
    }
    ++o;
  }
  if (i2 == e && m != e) { // move_backward(i1, m, e)
    for (I s = m, d = e; s != i1;) {
      iter_move(--d, --s);
    }
  }
  for (J s = bbuf; s != o; ++s, ++b) { // move(bbuf, o, b)
    iter_move(b, s);
  }
}

template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move>
  requires std::invocable<IterLess&, I, J> &&
         std::invocable<IterMove&, I, I> && std::invocable<IterMove&, J, I> && std::invocable<IterMove&, I, J>
void merge_left_buffer_indirect(I b, I m, I e, J bbuf, IterLess iter_less = {}, IterMove iter_move = {}) {
  J ebuf = bbuf;
  for (I s = b; s != m; ++s, ++ebuf) { // move(b, m, bbuf)
    iter_move(ebuf, s);
  }
  J i1 = bbuf;
  I i2 = m;
  I o = b;
  while (i1 != ebuf && i2 != e) {
    if (iter_less(i2, i1)) {
      iter_move(o, i2);
      ++i2;
    } else {
      iter_move(o, i1);
      ++i1;
    }
    ++o;
  }
  for (; i1 != ebuf; ++i1, ++o) { // move(i1, ebuf, o)
    iter_move(o, i1);
  }
}
```

The dispatchers and the recursion (`namespace detail`):

```cpp
template<typename I, typename J, typename Ops>
void merge_buffered_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (ebuf-bbuf >= e-b) {
    rf::merge_with_buffer_indirect(b, m, e, bbuf, std::ref(ops.less), std::ref(ops.move));
  } else {
    rf::merge_inplace_indirect(b, m, e, std::ref(ops.less), std::ref(ops.swap));
  }
}

template<typename I, typename J, typename Ops>
void merge_left_buffered_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (ebuf-bbuf >= m-b) {
    rf::merge_left_buffer_indirect(b, m, e, bbuf, std::ref(ops.less), std::ref(ops.move));
  } else {
    rf::merge_inplace_indirect(b, m, e, std::ref(ops.less), std::ref(ops.swap));
  }
}

template<typename I, typename J, typename Ops, typename Merge>
void top_down_merge_sort(I b, I e, J bbuf, J ebuf, Ops ops, Merge merge) {
  auto const len = e - b;
  if (len < 2) return;
  I const mid = b + len/2;
  detail::top_down_merge_sort(b, mid, bbuf, ebuf, ops, merge);
  detail::top_down_merge_sort(mid, e, bbuf, ebuf, ops, merge);
  merge(b, mid, e, bbuf, ebuf, ops);
}

struct merge_buffered_fn {
  void operator()(auto... args) const { detail::merge_buffered_impl(args...); }
};
struct merge_left_buffered_fn {
  void operator()(auto... args) const { detail::merge_left_buffered_impl(args...); }
};
```

The operations, and the two sorts:

```cpp
template<typename IterLess, typename IterMove, typename IterSwap, typename IterSave, typename ValIterLoad>
struct merge_ops {
  IterLess& less;
  IterMove& move;
  IterSwap& swap;
  IterSave& save;
  ValIterLoad& load;
};

template<typename I, typename Less>
struct value_merge_ops {
  rf::detail::iter_less_from<I, Less> less;
  rf::iter_move move;
  rf::iter_swap swap;
  rf::iter_save save;
  rf::valiter_load load;

  explicit value_merge_ops(Less l) : less(rf::make_iter_less<I>(std::move(l))) {}
  auto ops() { return detail::merge_ops{less, move, swap, save, load}; }
};

// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I, std::sized_sentinel_for<I> S,
         std::random_access_iterator J, typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_buffered_fn{});
}

// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I, std::sized_sentinel_for<I> S,
         std::random_access_iterator J, typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_left_buffer(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_left_buffered_fn{});
}
```

`merge_sortable<I, J, Less>` is `merge_sortable_iterators<I, J>`, which is

```
random_access_iterator<I> ∧ permutable<I> ∧ indirectly_movable_storable<I, I> ∧
random_access_iterator<J> ∧ indirectly_movable<I, J> ∧ indirectly_movable<J, I>
```

together with `indirect_strict_weak_order<Less, I>` and
`indirect_strict_weak_order<Less, I, J>`.

The function objects (`functional.hpp`):

```cpp
namespace detail {
template<std::input_iterator I, typename Less>
struct iter_less_from {
  Less less;
  template<std::input_iterator I1, std::input_iterator I2>
  bool operator()(I1 i, I2 j) { return std::invoke(less, *i, *j); }
  bool operator()(std::iter_value_t<I> const& v, I j) { return std::invoke(less, v, *j); }
};
}

template<std::input_iterator I, std::indirect_strict_weak_order<I> Less>
auto make_iter_less(Less less) {
  return detail::iter_less_from<I, Less>{std::move(less)};
}

struct iter_move {
  template<std::input_iterator I, std::input_iterator J>
    requires std::indirectly_movable<J, I>
  constexpr void operator()(I i, J j) const {
    *i = std::ranges::iter_move(j);
  }
};
```

`rf::iter_swap`, `rf::iter_save` and `rf::valiter_load` are empty classes too.
They are never called on the paths covered here (Lemma O).

The document covers both sorts with an explicit `less`. The default `less`
only supplies an argument. `e` may be a sentinel: it is only used in
`std::ranges::next(b, e)`, and (H-iter) states what that means.

### 0.2 Rocq (`models/sorts/Seq.v`, `models/sorts/Merge.v`)

```coq
Record seq (A : Type) := {
  v : ℕ → A;
  len : ℕ
}.
```

`Merge.v`, inside `Section Spec` with `Context {A : Type} `{TotalPreorder A}`:

```coq
Fixpoint merge_impl (a1 a2 : seq A) (res : ℕ → A) (i1 i2 i fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => res
  | S fuel' =>
    if (i1 <? len a1) && (!(i2 <? len a2) || (v a1 i1 ≼? v a2 i2)) then
      merge_impl a1 a2 (λ k, if k =? i then v a1 i1 else res k) (i1+1) i2 (i+1) fuel'
    else
      merge_impl a1 a2 (λ k, if k =? i then v a2 i2 else res k) i1 (i2+1) (i+1) fuel'
  end.

Definition merge (a1 a2 : seq A) : seq A :=
  {|v := merge_impl a1 a2 (v a1) 0 0 0 (len a1 + len a2); len := len a1 + len a2|}.

Fixpoint sort_impl (a : seq A) (fuel : ℕ) : seq A :=
  match fuel with
  | O => a
  | S fuel' =>
    if len a <? 2 then
      a
    else
      let mid := (len a)/2 in
      let a1 := sort_impl {|v := v a; len := mid|} fuel' in
      let a2 := sort_impl {|v := λ k, v a (k+mid); len := len a - mid|} fuel' in
      merge a1 a2
  end.

Definition sort (a : seq A) : seq A :=
  sort_impl a (len a).
```

`!` is `negb` and `x ≼? y` is `leb x y`. `&&` and `||` are `andb` and `orb`,
which are defined by a match on their first argument. So
`false && _ = false` and `true || _ = true`, whatever the second argument.

`MergeProofs.v` works in `Section Proofs` with the same context, and proves
`sort_is_correct : sort_correct_seq (A:=A) sort` (`SortCorrect.v`). For every
`a`:

- `sorted (sort a)`;
- there is `p : seq ℕ` with `len p = len a` and `permutation p a (sort a)`;
- `equal_after_seq a (sort a)`.

### 0.3 Notation

- `B` and `N` are the first argument of the sort and `distance(B, e)`. `ι(it)`
  is `distance(B, it)` for an iterator into `[B, B+N]`.
- `M` is `distance(bbuf, ebuf)`, and `κ(q)` is `distance(bbuf, q)` for an
  iterator into `[bbuf, ebuf]`.
- The parameters `b`, `m`, `e` of the inner functions are iterators into
  `[B, B+N]`. Inside a merge, `lo := ι(b)`, `mi := ι(m)` and `hi := ι(e)` are
  their values on entry. (`merge_with_buffer_indirect` increments its
  parameter `b` in its last loop.) Write `len1 := mi - lo`,
  `len2 := hi - mi` and `n := hi - lo`.
- `x[k]` is the value of element `k < N` of the range, and `y[k]` the value of
  buffer slot `k < M`. Both are values of `A` (§1.1). `x₀` is the contents of
  the range on entry, and `x_f` its contents on return.
- A position is *dead* when its object was moved from (H-move) and has not
  been assigned since. Its value is unspecified, and the proof never uses it.
  A position that is not dead is *live*.
- On naturals, `-` is truncated subtraction and `/` is floor division, as in
  Rocq. `a..b` is the half-open interval `[a, b)`.
- `r[i ↦ u]` is `λ k, if k =? i then u else r k`, the function built by each
  step of `merge_impl`.

### 0.4 Hypotheses

These are the semantic requirements of the concepts in the signatures, the
precondition comments, the requirement on buffers stated at the head of the
"Merges" section of `merge_sort.hpp`, and the assumptions listed at the end.

- **(H-range)** `[B, e)` is a bounded range of `N` dereferenceable
  positions, and so is `[bbuf, ebuf)`, with `M` positions. The buffer does not
  overlap `[B, B+N)`.
- **(H-iter)** `I` and `J` model `random_access_iterator`, and `S` models
  `sized_sentinel_for<I>`. For iterators into `[B, B+N]` and integers that
  keep the result in it: `ι(it + n) = ι(it) + n`, `ι(++it) = ι(it) + 1`,
  `ι(--it) = ι(it) - 1`, `it₁ - it₂ = ι(it₁) - ι(it₂)`, and
  `it₁ == it₂ ⇔ ι(it₁) = ι(it₂)`. The same holds for `J`, `κ` and
  `[bbuf, ebuf]`. `std::ranges::next(B, e)` is the iterator `B + N`.
  `ebuf-bbuf` and `e-b` are the integers `M` and `ι(e) - ι(b)`, and `>=`
  compares them as integers. Copying, comparing, destroying and doing
  arithmetic on iterators changes no element and returns normally.
- **(H-ref)** For a position `k < N`, `*it` with `ι(it) = k` refers to element
  `k`, and evaluating it changes nothing. The same holds for buffer slots.
- **(H-less)** `Less` models `indirect_strict_weak_order<Less, I>` and
  `indirect_strict_weak_order<Less, I, J>`. For an lvalue `l` of type `Less`,
  an iterator `p` of `I` holding a live value, and `q` of `I` or `J` holding a
  live value, `std::invoke(l, *p, *q)`:
  1. depends only on the values of `*p` and `*q` and on the value of `l`. For
     the `less` passed to the sort, this defines `lt : A → A → bool` (§1.1);
  2. does not modify its arguments, any other element of the range or of the
     buffer, or any element outside them. Effects on state that is not an
     element, such as a counter, are allowed;
  3. `lt` is a strict weak order;
  4. returns normally;
  5. Moving a `Less` gives an object with the same value. Moving and
     destroying `Less` objects return normally and modify no element.
- **(H-move)** For iterators `p`, `q` (of `I` or `J`, in the three
  combinations used: I←I, J←I and I←J) that denote different positions, `q`
  holding a live value `u`, the expression `*p = std::ranges::iter_move(q)`:
  - leaves `u` at the position of `p`, which becomes live;
  - makes the position of `q` dead;
  - changes no other element of the range or the buffer, and no element
    outside them;
  - returns normally.
- **(H-buf)** Every buffer slot holds an object that can be assigned to, as
  the "Merges" comment requires. If `iter_value_t<J>` is not
  `iter_value_t<I>`, a value of `A` moved into the buffer and back is the same
  value of `A`, and `less` compares it as that value (see below).
- **(H-size)** For `merge_sort`, `M ≥ N`. For `merge_sort_left_buffer`,
  `M ≥ N/2`. These are the conditions of the doc comments.

Most of this is implied by the signatures and preconditions:

- (H-range) is the two `bounded_range` preconditions plus the "must not
  overlap" requirement of the "Merges" comment. (H-iter) is the semantics of
  `random_access_iterator` and `sized_sentinel_for`.
- (H-less.1) and (H-less.3), and "does not modify its arguments" in (H-less.2),
  are the semantic requirements of `indirect_strict_weak_order` through
  `strict_weak_order` and `regular_invocable`. The second concept,
  `indirect_strict_weak_order<Less, I, J>`, covers the mixed call made by
  `merge_left_buffer` (Lemma W). The same-value part of (H-less.5) comes from
  `copy_constructible<Less>`.
- The first two items of (H-move) are the semantics of `indirectly_writable`,
  which `indirectly_movable<In, Out>` requires for
  `*o = ranges::iter_move(i)`:
  - after `*o = E`, `*o` is equal to the value of `E` before the assignment;
  - when `E` is an xvalue, as here, the object it denotes is left in a valid
    but unspecified state.

  The three combinations are given by `indirectly_movable_storable<I, I>`,
  `indirectly_movable<I, J>` and `indirectly_movable<J, I>`.

The rest are additional assumptions, as in `shell-proofs.md` §0.4:

- (H-ref) for proxy reference types;
- the frame parts of (H-less.2), (H-less.5) and (H-move): the concepts
  restrict what happens to the arguments, not to other objects;
- the normal returns in (H-less.4), (H-less.5) and (H-move);
- (H-buf) when the buffer's value type is not `iter_value_t<I>`. With the same
  value type, as with `std::vector<T>` for both, (H-buf) is only the
  "can be assigned to" requirement of the comment, and the rest follows from
  (H-move).

(H-move) is only stated for distinct positions. Lemma C1 and Lemma C2 below
show that the merges never move an element onto itself, which is also the
requirement "never called with p == q" of the `merge_indirect_ops` comment.

### 0.5 The function objects

Inside the merges called by `merge_sort` or `merge_sort_left_buffer`:

- `iter_less` is a `std::reference_wrapper` to the member `less` of the local
  `ops` of the sort, an `iter_less_from<I, Less>`. Its own member is written
  `less*`, to distinguish it from the parameter `less` of the sort.
- `iter_move` is a `std::reference_wrapper` to the member `move`, an
  `rf::iter_move`.

> **Lemma O (plumbing).** `ops.ops()` returns a `merge_ops` of references to
> the five members of `ops`, which lives until the sort returns. Every copy of
> `Ops` made by `top_down_merge_sort`, by `merge_buffered_fn` or
> `merge_left_buffered_fn`, and by the `_impl` dispatchers copies these
> references. So every merge uses the same two objects `ops.less` and
> `ops.move`. Under (H-size), `ops.swap`, `ops.save` and `ops.load` are never
> called (Lemma B). None of these copies touches an element.

*Proof.* `merge_ops` holds five lvalue references, and its implicit copy
constructor copies them. The `auto... args` of the `_fn` structs and the
by-value parameters copy iterators (H-iter) and `merge_ops` objects. The
calls `std::ref(ops.less)` and `std::ref(ops.move)` make reference wrappers
to the referents. The branch that would use `ops.swap` is the in-place merge,
which Lemma B excludes. `save` and `load` are not mentioned in these two
dispatchers at all. ∎

> **Lemma W (`iter_less`).** Let `p` be an iterator of `I` and `q` one of `I`
> or `J`, holding live values `u` and `w`. Then `iter_less(p, q)` returns
> `lt(u, w)`, changes no element, leaves `p` and `q` unchanged, and returns
> normally.

*Proof.*
- `reference_wrapper::operator()` forwards to `std::invoke` on the referent,
  an lvalue `iter_less_from<I, Less>`.
- Overload resolution, for arguments of types `I, I` or `I, J`: the template
  `operator()(I1, I2)` is an exact match. The other overload takes
  `iter_value_t<I> const&` first. An `I` reaches that type at best by a
  user-defined conversion, so that overload is worse or not viable.
- The template copies `p` and `q` (H-iter), evaluates `*i` and `*j` (H-ref),
  and calls `std::invoke(less*, *i, *j)` on the lvalue member, with arguments
  `iter_reference_t<I>` and `iter_reference_t<I>` or `iter_reference_t<J>`.
  That is the call form of (H-less).
- `less*` was obtained from the sort's `less` by moves. The moves are: into
  the parameter `l`, into the parameter of `make_iter_less`, into the member
  of the returned aggregate, and from that prvalue into `ops.less`, which is
  guaranteed copy elision. By (H-less.5), `less*` has the value of `less`, so
  the call computes `lt(u, w)` (H-less.1).
- It changes no element (H-less.2), and returns normally (H-less.4).
- The caller's `p` and `q` were passed by value. ∎

> **Lemma V (`iter_move`).** For iterators `p`, `q` in one of the three
> combinations of (H-move), at different positions, with `q` live,
> `iter_move(p, q)` has the effect of (H-move), leaves `p` and `q` unchanged,
> and returns normally.

*Proof.* The wrapper forwards to `rf::iter_move::operator()(I i, J j)`. Its
constraint `indirectly_movable<J, I>` holds for the three combinations
(§0.1). The body is `*i = std::ranges::iter_move(j)` on copies of `p` and `q`,
which is (H-move). ∎

## 1. Instantiating the Rocq parameters

### 1.1 The element type and the preorder

Take `A` to be the set of values of `iter_value_t<I>`, and

```coq
leb u w := negb (lt w u)        (* u ≼ w  iff  not (w < u) *)
```

> **Lemma P.** Under (H-less.3), `leb` satisfies `leb_total` and `leb_trans`,
> so `(A, leb)` is an instance of `TotalPreorder`.

*Proof.* This is Lemma P of `shell-proofs.md` §1.1, word for word.
Asymmetry of `lt` gives totality. Negative transitivity of `lt`, which comes
from the transitivity of incomparability, gives transitivity of `leb`. ∎

The key identity of §4 is

```
lt(w, u) = negb (leb u w)                                          (K)
```

It holds by definition of `leb`. Its right-hand side, with `u := v a1 i1` and
`w := v a2 i2`, is the negation of the comparison in `merge_impl`.

### 1.2 Seq views and agreement

`sort_impl` and `merge` use `v` beyond `len`. The left half
`{|v := v a; len := mid|}` keeps the whole of `v a`, and `merge` starts from
`res := v a1`. So the result of `sort` is a function on all of `ℕ`, while the
C++ range only has `N` elements. Two seqs *agree*, written `a ≈ a'`, when
`len a = len a'` and `v a k = v a' k` for every `k < len a`.

If `N ≥ 1`, let `pad := x₀[0]`. For contents `x` and a subrange `lo..lo+n` of
`0..N`, the *view* of that subrange is

```
ŝ(x, lo, n) := {| v := λ k, if k <? n then x[lo + k] else pad; len := n |}
```

It reads only live positions when every position of the subrange is live.
Every claim below is about agreement, so the choice of `pad` does not matter.

## 2. Rocq small-step semantics of `merge`

Fix `a1` and `a2`. Write `n := len a1 + len a2`, `u := v a1 i1` and
`w := v a2 i2`.

**Configurations.** `MI(res, i1, i2, i, fuel)` means that
`merge_impl a1 a2 res i1 i2 i fuel` is being evaluated, and `Done(r)` that
the result is `r`.

**Transitions.** Each transition is one unfolding of `merge_impl`.

| name | from | to | side condition |
|---|---|---|---|
| MF | `MI(res, i1, i2, i, 0)` | `Done(res)` | |
| ML | `MI(res, i1, i2, i, S f)` | `MI(res[i ↦ u], i1+1, i2, i+1, f)` | `i1 < len a1`, `i2 < len a2`, `leb u w = true` |
| MR | `MI(res, i1, i2, i, S f)` | `MI(res[i ↦ w], i1, i2+1, i+1, f)` | `i1 < len a1`, `i2 < len a2`, `leb u w = false` |
| ML′ | `MI(res, i1, i2, i, S f)` | `MI(res[i ↦ u], i1+1, i2, i+1, f)` | `i1 < len a1`, `i2 ≥ len a2` |
| MR′ | `MI(res, i1, i2, i, S f)` | `MI(res[i ↦ w], i1, i2+1, i+1, f)` | `i1 ≥ len a1` |

The test of `merge_impl` is `andb (i1 <? len a1) (orb (negb (i2 <? len a2)) (leb u w))`.

- If `i1 ≥ len a1`, the test is `false` by the first argument of `andb`: MR′.
- If `i1 < len a1` and `i2 ≥ len a2`, it is `true` by the first argument of
  `orb`: ML′.
- Otherwise it is `leb u w`: ML or MR.

So the rules are exhaustive and disjoint, and the machine is deterministic.

**Comparisons.** ML and MR are the *comparing steps*. They are exactly the
steps whose branch depends on `leb u w`. In the other steps, `andb` or `orb`
decides from its first argument, and a lazy evaluation of `merge_impl` would
not evaluate `leb` at all. The *comparison* of a comparing step is the pair
`(i1, i2)` together with its result `negb (leb u w)`, which is `true` for MR.
`cmps(a1, a2)` is the list of the comparisons of the run from
`MI(v a1, 0, 0, 0, n)`, in order.

> **Lemma I (invariant and adequacy).** Every configuration reached from
> `MI(v a1, 0, 0, 0, n)` satisfies `i = i1 + i2`, `i + fuel = n`,
> `i1 ≤ len a1` and `i2 ≤ len a2`. When `fuel ≥ 1`, at least one of
> `i1 < len a1` and `i2 < len a2` holds, and MR′ is only taken with
> `i2 < len a2`. The run ends in `Done(v (merge a1 a2))`.

*Proof.* The equalities hold initially, and every rule except MF adds 1 to
`i` and to `i1` or `i2`, and takes 1 from `fuel`. ML and ML′ need
`i1 < len a1`. MR needs `i2 < len a2`. MR′ is taken with `i1 = len a1`, and
`i < n` (because `fuel ≥ 1`) then gives `i2 < len a2`. Each rule is one
unfolding of `merge_impl`, and the fuel decreases, so the run ends with MF,
in `Done(merge_impl a1 a2 (v a1) 0 0 0 n) = Done(v (merge a1 a2))`. ∎

> **Lemma T (tails).** Let `MI(r, i1, i2, i, F)` be reached from the initial
> configuration.
> 1. If `i1 = len a1`, the run reaches `Done(r')` by MR′ steps only, where
>    `r' k = r k` for `k < i`, and `r' (i + j) = v a2 (i2 + j)` for `j < F`.
> 2. If `i2 = len a2` and `i1 < len a1`, the run reaches `Done(r')` by ML′
>    steps only, where `r' k = r k` for `k < i`, and
>    `r' (i + j) = v a1 (i1 + j)` for `j < F`.
>
> In both cases the tail makes no comparison.

*Proof.* Induction on `F`. In case 1, `i1 ≥ len a1` selects MR′, which keeps
`i1 = len a1`, writes `v a2 i2` at `i`, and leaves positions other than `i`
unchanged. In case 2, `i2 ≥ len a2` and `i1 < len a1` select ML′. After the
step, either `i1 < len a1` still holds, or `i1 = len a1`, in which case
`F - 1 = n - i - 1 = 0` by Lemma I and MF ends the run. ∎

> **Lemma E (congruence).** If `a1 ≈ a1'` and `a2 ≈ a2'`, then
> `merge a1 a2 ≈ merge a1' a2'` and `cmps(a1, a2) = cmps(a1', a2')`.

*Proof.* Run the two machines side by side from `MI(v a1, 0, 0, 0, n)` and
`MI(v a1', 0, 0, 0, n)`. They have the same `n`, because the lengths agree.
We show by induction that they stay at configurations with the same
`i1, i2, i, fuel`, and with `res` functions that agree on `0..i`.

- The rule is chosen from `i1 < len a1`, `i2 < len a2` and, only when both
  hold, `leb (v a1 i1) (v a2 i2)`. Its arguments are positions in range, so
  the same rule fires on both sides, with the same comparison.
- The value written at `i` is `v a1 i1` with `i1 < len a1` (ML, ML′), or
  `v a2 i2` with `i2 < len a2` (MR, and MR′ by Lemma I). So it is the same on
  both sides.
- The `res` functions thus agree on `0..i+1`.

At `Done`, `i = n`, so the results agree on `0..n`. Both merges have length
`n`. ∎

`merge` is the only place where `v` beyond `len` could leak into the result.
Lemma E shows that it does not, which is why agreement is enough everywhere
below.

**The comparisons of `sort_impl`.** For an offset `lo`, define the list of
comparisons of `sort_impl a f`, with offsets, by the same recursion:

```
Tr(a, 0, lo)     := []
Tr(a, S f', lo)  := []                                         if len a < 2
Tr(a, S f', lo)  := Tr(aL, f', lo) ++ Tr(aR, f', lo + mid)
                    ++ [ (lo, mid, j1, j2, β) | (j1, j2, β) ∈ cmps(s1, s2) ]
                                                               otherwise
```

Here `mid`, `aL := {|v := v a; len := mid|}`,
`aR := {|v := λ k, v a (k+mid); len := len a - mid|}`, and
`s1 := sort_impl aL f'`, `s2 := sort_impl aR f'` are as in `sort_impl`.
`(lo, mid, j1, j2, β)` means: "in the merge of the subrange starting at `lo`
with left length `mid`, element `j1` of the left run is compared with element
`j2` of the right run, with result `β`". This is the order in which the
evaluation of `sort_impl` needs the comparisons: the left half, then the
right half, then the merge. By Lemma E and induction, `Tr` and `sort_impl` map
agreeing seqs to equal lists and agreeing results.

> **Lemma Fu (fuel).** If `len a = n ≥ 2` and `f ≥ n`, then `f = S f'` with
> `mid := n/2` satisfying `1 ≤ mid ≤ f'` and `1 ≤ n - mid ≤ f'`.

*Proof.* `n ≥ 2` gives `1 ≤ n/2` and `n/2 ≤ n - 1`, so also
`1 ≤ n - n/2 ≤ n - 1`. `f ≥ 2` is a successor, and `f' = f - 1 ≥ n - 1`. ∎

## 3. C++ small-step semantics of the two merges

Each merge is given `b`, `m`, `e` and `bbuf`, with `lo ≤ mi ≤ hi ≤ N`, and
the contents `x` of the range on entry. Its *ghost inputs* are the views of
its two runs on entry:

```
a1 := ŝ(x, lo, len1)          a2 := ŝ(x, mi, len2)
```

They are fixed for the whole call, and the program never reads them. The
merge lemmas of §4 assume that every position of `lo..hi` is live on entry,
and that the buffer holds enough slots:
`M ≥ n` for `merge_with_buffer_indirect`, `M ≥ len1` for
`merge_left_buffer_indirect`.

### 3.1 `merge_with_buffer_indirect`

The program points:

| point | about to execute |
|---|---|
| W0 | `I i1 = b; I i2 = m; J o = bbuf;` |
| W1 | the loop test `i1 != m && i2 != e` |
| W2 | `iter_less(i2, i1)` |
| W3 | `iter_move(o, i2)` |
| W4 | `++i2` |
| W5 | `iter_move(o, i1)` |
| W6 | `++i1` |
| W7 | `++o` |
| WT | the tail: `if (i2 == e && m != e) …` and the loop `for (J s = bbuf; …)`, then return |

The control flow is W0 → W1. W1 → W2 if the test is true, else W1 → WT.
W2 → W3 if `iter_less` returns `true`, else W2 → W5. Then W3 → W4 → W7,
W5 → W6 → W7, and W7 → W1. The `&&` does not evaluate `i2 != e` when
`i1 != m` is false, and neither operand has an effect (H-iter). The tail WT
makes no `iter_less` call. It is treated as one macro step in §4.1, with its
own small loop invariants.

At the points W1 to W7, write

```
c1 := ι(i1) - lo        c2 := ι(i2) - mi        c_o := κ(o)
```

> **Lemma C1 (invariant of `merge_with_buffer_indirect`).** In every reached
> state from W1 to W7:
> 1. `0 ≤ c1 ≤ len1`, `0 ≤ c2 ≤ len2`, and `c_o = c1 + c2` at W1, W2, W3
>    and W5. At W4 and W6 one move has been made, so `c_o = c1 + c2` still,
>    with the corresponding cursor not yet advanced. At W7 the cursor has
>    advanced, so `c_o + 1 = c1 + c2`.
> 2. **Live inputs:** `x[lo + k] = v a1 k` for `c1 ≤ k < len1`, and
>    `x[mi + k] = v a2 k` for `c2 ≤ k < len2`. These positions are live,
>    except `mi + c2` at W4 and `lo + c1` at W6, which were just moved from.
> 3. **Frame:** apart from these, the loop has only made dead the positions
>    `lo..lo+c1` and `mi..mi+c2`, and has only written the buffer slots
>    `0..c_o` (plus slot `c_o` at W4 and W6). It has written no other
>    element.
> 4. At W2, W3 and W5, `c1 < len1` and `c2 < len2`. So `i1`, `i2` denote
>    live positions, `κ(o) = c1 + c2 < n ≤ M`, and the moves at W3 and W5
>    are between the range and the buffer, hence between distinct positions
>    (H-range). Lemmas W and V apply.

*Proof.* Induction on the steps. W0 → W1 sets `c1 = c2 = c_o = 0`. The test
at W1 is true exactly when `c1 < len1` and `c2 < len2` (H-iter), which gives
item 4. `iter_less` changes nothing (Lemma W). A move at W3 or W5 writes slot
`c_o` and makes `mi + c2` or `lo + c1` dead (Lemma V). The following `++i2`
or `++i1` takes that position out of the live intervals of item 2, and `++o`
restores `c_o = c1 + c2`. ∎

### 3.2 `merge_left_buffer_indirect`

| point | about to execute |
|---|---|
| L0 | `J ebuf = bbuf;` and the loop `for (I s = b; s != m; ++s, ++ebuf) iter_move(ebuf, s);` |
| L0′ | `J i1 = bbuf; I i2 = m; I o = b;` |
| L1 | the loop test `i1 != ebuf && i2 != e` |
| L2 | `iter_less(i2, i1)` |
| L3 | `iter_move(o, i2)` |
| L4 | `++i2` |
| L5 | `iter_move(o, i1)` |
| L6 | `++i1` |
| L7 | `++o` |
| LT | the tail loop `for (; i1 != ebuf; ++i1, ++o) iter_move(o, i1);`, then return |

`ebuf` here is a local of the merge, not the buffer end of the sort. The
control flow is the same as in §3.1.

**The copy phase L0.** Its loop moves `x[lo + k]` to slot `k` for
`k = 0, 1, …, len1 - 1`. These are moves from the range to the buffer, so
from distinct positions, with `k < len1 ≤ M` (Lemma V). On leaving it,
`κ(ebuf) = len1`, `y[k] = v a1 k` for `k < len1`, the positions `lo..mi` are
dead, and nothing else has changed. By (H-buf), the buffer values are the
values of `A` they had in the range.

At the points L1 to L7, write

```
c1 := κ(i1)        c2 := ι(i2) - mi        c_o := ι(o) - lo
```

> **Lemma C2 (invariant of `merge_left_buffer_indirect`).** In every reached
> state from L1 to L7:
> 1. `0 ≤ c1 ≤ len1` and `0 ≤ c2 ≤ len2`, with `c_o` related to them as in
>    Lemma C1.1.
> 2. **Live inputs:** `y[k] = v a1 k` for `c1 ≤ k < len1`, and
>    `x[mi + k] = v a2 k` for `c2 ≤ k < len2`. These positions are live,
>    except `mi + c2` at L4 and slot `c1` at L6, which were just moved from.
> 3. **No overtaking:** the positions `lo + c_o .. mi + c2` of the range are
>    dead. At L1, `lo + c_o = mi + c2 - (len1 - c1)`, so `lo + c_o < mi + c2`
>    whenever `c1 < len1`.
> 4. **Frame:** the output positions `lo..lo+c_o` are live (they are
>    described in §4.2). Nothing outside `lo..hi` and the slots `0..len1` has
>    been written.
> 5. At L2, L3 and L5, `c1 < len1` and `c2 < len2`. So the iterators denote
>    live positions, and the target `o` of the moves at L3 and L5 is a dead
>    position of the range, different from `i2` (item 3) and from the buffer
>    slot `i1` (H-range). Lemmas W and V apply.

*Proof.* Induction on the steps, starting from the state left by L0:
`c1 = c2 = c_o = 0`, and all of `lo..mi` is dead.

- At L1, `lo + c_o = lo + c1 + c2 = mi - len1 + c1 + c2`, which gives the
  equation of item 3.
- A move at L3 writes position `lo + c_o` and makes `mi + c2` dead. Then
  `++i2` and `++o` shift both ends of the dead interval by one, so it stays
  `lo + c_o .. mi + c2`.
- A move at L5 writes `lo + c_o` and makes slot `c1` dead. Then `++i1` and
  `++o` shorten the dead interval of the range by one at its lower end. It
  stays nonempty or becomes empty exactly when `c1 = len1`, by item 3.
- The other items are as in Lemma C1. ∎

## 4. Abstraction functions and step correspondence of the merges

### 4.1 `merge_with_buffer_indirect`

Let `r̂` be the function `λ k, if k <? c_o then y[k] else v a1 k`, where `y`
is the current buffer. Define α on the points W0 to W7 by

| point | α(state) |
|---|---|
| W0 | `MI(v a1, 0, 0, 0, n)` |
| W1, W2 | `MI(r̂, c1, c2, c_o, n - c_o)` |
| W3 | `MI(r̂[c_o ↦ x[mi + c2]], c1, c2 + 1, c_o + 1, n - c_o - 1)` |
| W4 | `MI(r̂′, c1, c2 + 1, c_o + 1, n - c_o - 1)` where `r̂′` uses `c_o + 1` |
| W5 | `MI(r̂[c_o ↦ x[lo + c1]], c1 + 1, c2, c_o + 1, n - c_o - 1)` |
| W6 | `MI(r̂′, c1 + 1, c2, c_o + 1, n - c_o - 1)` |
| W7 | `MI(r̂′, c1, c2, c_o + 1, n - c_o - 1)` |

At W7 the cursor has already advanced, so `c1` or `c2` is the new value.
As in `shell-proofs.md`, the points W3 to W7 are behind the machine: the
comparison has been made, but the move and the increments have not all run,
and α shows the configuration after them. α reads only live values:
`x[mi + c2]` at W3 and `x[lo + c1]` at W5 are live by Lemma C1.4, and `r̂`
reads the written slots `0..c_o`.

**Step table.**

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | W0 → W1 | stutter | `c1 = c2 = c_o = 0`, so `r̂ = v a1` |
| 2 | W1 → W2 (test true) | stutter | test only; gives `c1 < len1`, `c2 < len2` |
| 3 | W2 → W3 (`iter_less` true) | **MR** | see below |
| 4 | W2 → W5 (`iter_less` false) | **ML** | see below |
| 5 | W3 → W4: `iter_move(o, i2)` | stutter | the move puts the value of `x[mi + c2]` before the step into slot `c_o` (Lemma V), so `r̂′` after the step is `r̂[c_o ↦ x[mi + c2]]` before it, and α(W4) = α(W3) |
| 6 | W4 → W7: `++i2` | stutter | `c2` becomes `c2 + 1`; α(W7) is α(W4) |
| 7 | W5 → W6: `iter_move(o, i1)` | stutter | as row 5, with `x[lo + c1]` |
| 8 | W6 → W7: `++i1` | stutter | as row 6 |
| 9 | W7 → W1: `++o` | stutter | `c_o` becomes `c_o + 1`; α(W1) is α(W7) |
| 10 | W1 → WT (test false) | tail | Lemma T, below |

**Rows 3 and 4 (MR and ML).** At W2, `α = MI(r̂, c1, c2, c_o, n - c_o)` with
`c1 < len1` and `c2 < len2` (Lemma C1.4), so `n - c_o ≥ 1` is a successor.
By Lemma C1.2, `v a1 c1 = x[lo + c1]` and `v a2 c2 = x[mi + c2]`, which are
the values at `i1` and `i2`. By Lemma W, the C++ test is
`lt(x[mi + c2], x[lo + c1])`. By (K), that is
`negb (leb (v a1 c1) (v a2 c2))`.
- If it is `true`, `leb = false` and MR applies. MR gives
  `MI(r̂[c_o ↦ v a2 c2], c1, c2 + 1, c_o + 1, n - c_o - 1)`, which is α(W3).
- If it is `false`, ML applies and gives
  `MI(r̂[c_o ↦ v a1 c1], c1 + 1, c2, c_o + 1, n - c_o - 1)`, which is α(W5).

In both cases `x` and the buffer are unchanged (Lemma W). The C++ call has
arguments at positions `lo + len1 + c2` and `lo + c1`, and it returns the
result of the machine's comparison `(c1, c2)`.

**Row 10 (the tail).** At W1 with a false test,
`α = MI(r̂, c1, c2, c_o, n - c_o)`, with `c1 = len1` or `c2 = len2`. The
machine finishes by Lemma T, making no comparison, and the tail WT calls no
`iter_less`. It remains to show that WT leaves `x[lo + k] = r' k` for every
`k < n`, where `Done(r')` is the end of the machine run.

- **Case `i2 != e` or `m == e`: the test of `if` is false.**
  - If `m == e`, then `len2 = 0`. The loop never iterated, because `i2 == e`
    from the start, so `c_o = 0`. Nothing is moved, `x` is the entry
    contents, and Lemma T.2 (or `n = 0`) gives `r' k = v a1 k = x[lo + k]`.
  - Otherwise `c1 = len1` and `c2 < len2`, so `c_o = len1 + c2` and
    `lo + c_o = mi + c2`. The loop `for (J s = bbuf; s != o; ++s, ++b)` moves
    slot `k` to position `lo + k` for `k < c_o`. These targets lie below
    `mi + c2`, so they are dead (Lemma C1.3), and every move goes from the
    buffer to the range, between distinct positions. Afterwards,
    `x[lo + k] = y[k] = r̂ k` for `k < c_o`. The positions
    `lo + c_o + j = mi + c2 + j` still hold `v a2 (c2 + j)` for
    `j < len2 - c2`. That is `r'` by Lemma T.1.
- **Case `i2 == e` and `m != e`: the test is true.** Then `c2 = len2 ≥ 1`,
  and the remaining left run is at `lo + c1 .. mi`. The loop
  `for (I s = m, d = e; s != i1;) iter_move(--d, --s);` keeps
  `ι(d) - ι(s) = len2 ≥ 1`. Its invariant at the test is:
  - positions `ι(d) .. hi` hold `v a1 (ι(s) - lo + j)` for
    `j < hi - ι(d)`;
  - positions `lo + c1 .. ι(s)` still hold their live values;
  - the positions in between are dead.

  Initially `s = m` and `d = e`, and the dead part `mi .. hi` is the right
  run, all moved from because `c2 = len2`. Each step decrements both
  iterators and moves `ι(s) - 1` to `ι(d) - 1`. These are distinct
  (`len2 ≥ 1`), and the target lies in the dead part
  `ι(s) .. ι(s) + len2`, so no live value is overwritten. After the step,
  the source is dead and the target holds the next value, so the invariant
  holds again. The loop stops at `ι(s) = lo + c1`, with
  `x[lo + c_o + j] = v a1 (c1 + j)` for `j < len1 - c1`, since
  `c_o = c1 + len2`. Then the copy-back fills `lo .. lo + c_o` from slots
  `0..c_o`, as in the first case. Those positions are dead: `lo .. lo + c1`
  were moved from by the loop, and `lo + c1 .. lo + c_o` is the final dead
  part. That is `r'` by Lemma T.2. Here `c1 < len1`, because the runs cannot
  both be exhausted at the exit of a loop that ran: each iteration advances
  only one of them. If the loop did not run, then `len1 = 0` and `c2 = 0`,
  which contradicts `c2 = len2 ≥ 1`.

The guard `m != e` matters: with `m == e` the loop would start with
`d == s` and move an element onto itself (§6.2).

> **Lemma M1 (`merge_with_buffer_indirect` refines `merge`).** Assume that the
> positions `lo..hi` are live on entry and `M ≥ n`. Then the call terminates,
> and on return:
> 1. `ŝ(x_f, lo, n) ≈ merge a1 a2`;
> 2. its `iter_less` calls are, in order, one call for each element
>    `(j1, j2, β)` of `cmps(a1, a2)`, with arguments at positions
>    `(lo + len1 + j2, lo + j1)` and result `β`;
> 3. it has written only the positions `lo..hi` of the range and the buffer
>    slots `0..n`. The positions `lo..hi` are live again, and the slots are
>    dead or hold copies that will not be used.

*Proof.* By the step table and Lemma I, the sequence of α images, with
repeated entries merged, is the run of the machine from
`MI(v a1, 0, 0, 0, n)` up to the exit of the loop. Merging loses no machine
step, because no rule leaves the configuration unchanged. The only
non-stutter rows are 3 and 4, and they correspond one to one to the ML and MR
steps, in order. The loop terminates, because `c1 + c2` increases on every
iteration and is at most `n`. The tail terminates, and row 10 gives
`x_f[lo + k] = r' k` for `k < n`, where `r' = v (merge a1 a2)` by Lemma I.
The frame comes from Lemmas C1.3, V and W, and from the tail analysis. ∎

### 4.2 `merge_left_buffer_indirect`

Let `r̂ := λ k, if k <? c_o then x[lo + k] else v a1 k`. The output now goes
to the range. Define α by the table of §4.1, with:

- W0 replaced by the copy phase L0 and the initialisation L0′, at which
  `α = MI(v a1, 0, 0, 0, n)`;
- W1 to W7 replaced by L1 to L7;
- the values `x[mi + c2]` and `x[lo + c1]` at W3 and W5 replaced by
  `x[mi + c2]` and `y[c1]`.

**Step table.** All steps of L0 and L0′ are stutters: they leave α at
`MI(v a1, 0, 0, 0, n)`, because the view of the machine does not mention the
range or the buffer before the merge loop. The loop steps are the rows 2 to 10
of §4.1, with these changes:

- At L2, by Lemma C2.2 and Lemma W (the `I, J` case), the C++ test is
  `lt(x[mi + c2], y[c1]) = lt(v a2 c2, v a1 c1)`. By (K), the MR/ML check is
  the same as rows 3 and 4. The call has arguments at position
  `lo + len1 + c2` and buffer slot `c1`.
- The moves at L3 and L5 write position `lo + c_o`. By Lemma C2.5 it is dead
  and distinct from the source, so `r̂` grows by `x[mi + c2]` or `y[c1]`, as
  α shows.

**The tail LT.** At L1 with a false test, `c1 = len1` or `c2 = len2`.

- If `c1 = len1`, the tail loop does nothing. By Lemma C2.3,
  `lo + c_o = mi + c2`, and the positions `mi + c2 + j` still hold
  `v a2 (c2 + j)`. That is `r'` by Lemma T.1.
- If `c1 < len1`, then `c2 = len2` and `lo + c_o = hi - (len1 - c1)`. The loop
  moves slot `c1 + j` to position `lo + c_o + j` for `j < len1 - c1`. The
  targets are the dead interval `lo + c_o .. hi` of Lemma C2.3, and the
  moves go from the buffer to the range. Afterwards,
  `x[lo + c_o + j] = v a1 (c1 + j)`. That is `r'` by Lemma T.2.

> **Lemma M2 (`merge_left_buffer_indirect` refines `merge`).** Assume that the
> positions `lo..hi` are live on entry and `M ≥ len1`. Then the call
> terminates, and on return:
> 1. `ŝ(x_f, lo, n) ≈ merge a1 a2`;
> 2. its `iter_less` calls are, in order, one call for each element
>    `(j1, j2, β)` of `cmps(a1, a2)`, with arguments at position
>    `lo + len1 + j2` and buffer slot `j1`, and result `β`;
> 3. it has written only the positions `lo..hi` and the buffer slots
>    `0..len1`, and the positions `lo..hi` are live again.

*Proof.* As for Lemma M1, with Lemma C2 instead of Lemma C1. The copy phase
makes `len1` moves and no comparison. ∎

Lemmas M1 and M2 make the same comparisons on the same values with the same
results. Only the positions of the left elements differ (range or buffer),
and so do the moves. This is the "same comparisons as merge_with_buffer" of
the comment.

## 5. The two sorts

### 5.1 Dispatch

> **Lemma B (the buffer branch is always taken).** Under (H-size), every call
> `merge(b', mid, e', bbuf, ebuf, ops)` made by `top_down_merge_sort` from the
> sort has `n' := ι(e') - ι(b') ≤ N` and `ι(mid) - ι(b') = n'/2 ≤ N/2`. So
> `merge_buffered_impl` takes its first branch (`M ≥ N ≥ n'`), and so does
> `merge_left_buffered_impl` (`M ≥ N/2 ≥ n'/2`). `merge_inplace_indirect` is
> never called.

*Proof.* Every subrange passed to `top_down_merge_sort` is contained in
`[B, B+N)`, and `mid` is `b' + n'/2` (H-iter). Floor division is monotone. ∎

The buffer slots that a merge needs are then available: `n' ≤ M` for
Lemma M1, and `n'/2 ≤ M` for Lemma M2.

### 5.2 The recursion

> **Lemma TD.** Let `top_down_merge_sort(b', e', bbuf, ebuf, ops, merge)` be
> called from the sort, with `lo := ι(b')`, `n := ι(e') - lo`, contents `x`,
> and every position of `lo..lo+n` live. Let `a` be any seq with
> `a ≈ ŝ(x, lo, n)`, and let `f ≥ n`. Then the call terminates, and on return,
> with contents `x'`:
> 1. `ŝ(x', lo, n) ≈ sort_impl a f`;
> 2. its `iter_less` calls are, in order, one call for each element of
>    `Tr(a, f, lo)`. An element `(lo', mid', j1, j2, β)` is the call with
>    result `β` and arguments
>    - for `merge_sort`: positions `(lo' + mid' + j2, lo' + j1)`;
>    - for `merge_sort_left_buffer`: position `lo' + mid' + j2` and buffer
>      slot `j1`;
> 3. `x'` equals `x` outside `lo..lo+n`, the positions of `lo..lo+n` are
>    live, and no element outside the range and the buffer was written.

*Proof.* Strong induction on `n`.

- **`n < 2`.** The test `len < 2` is true, and the call returns at once.
  - If `f = 0`, `sort_impl a 0 = a`.
  - Otherwise `len a = n < 2`, so `sort_impl a f = a`.

  In both cases `a ≈ ŝ(x, lo, n) = ŝ(x', lo, n)`, and `Tr(a, f, lo) = []`.
- **`n ≥ 2`.** By Lemma Fu, `f = S f'`, and `mid := n/2` satisfies
  `1 ≤ mid, n - mid ≤ f'`. The iterator `mid` of the code is `b' + n/2`, at
  position `lo + mid`. The model evaluates
  `sort_impl a (S f') = merge s1 s2`, with `aL`, `aR`, `s1`, `s2` as in §2.
  1. *Left call*, on `lo..lo+mid`.
     `aL = {|v := v a; len := mid|} ≈ ŝ(x, lo, mid)`, because
     `v a k = x[lo + k]` for `k < mid < n`. By the induction hypothesis with
     `f' ≥ mid`, it returns contents `x1` with `ŝ(x1, lo, mid) ≈ s1`, makes
     the calls of `Tr(aL, f', lo)`, and leaves `x1 = x` outside `lo..lo+mid`.
  2. *Right call*, on `lo+mid..lo+n`.
     `aR = {|v := λ k, v a (k+mid); len := n - mid|} ≈ ŝ(x1, lo + mid, n - mid)`,
     because `v a (k + mid) = x[lo + mid + k] = x1[lo + mid + k]` for
     `k < n - mid`. The induction hypothesis with `f' ≥ n - mid` gives
     contents `x2` with `ŝ(x2, lo + mid, n - mid) ≈ s2`, makes the calls of
     `Tr(aR, f', lo + mid)`, and leaves `x2 = x1` outside. In particular,
     `ŝ(x2, lo, mid) = ŝ(x1, lo, mid) ≈ s1`.
  3. *Merge*, through `merge_buffered_fn` or `merge_left_buffered_fn` and the
     dispatcher, which by Lemma B calls `merge_with_buffer_indirect` or
     `merge_left_buffer_indirect` on `b', mid, e'` with `len1 = mid`. Its
     ghost inputs are `ŝ(x2, lo, mid) ≈ s1` and
     `ŝ(x2, lo + mid, n - mid) ≈ s2`. By Lemma M1 or Lemma M2, it returns
     contents `x'` with
     `ŝ(x', lo, n) ≈ merge (ŝ(x2, lo, mid)) (ŝ(x2, lo + mid, n - mid))`.
     It makes the calls of the `cmps` of these inputs, which by Lemma E are
     the elements of `cmps(s1, s2)`, at the stated positions. By Lemma E
     again, the right-hand side is `≈ merge s1 s2 = sort_impl a (S f')`.

  The three parts run in this order, which is the order of `Tr`. The frame
  follows from the frames of the parts. Termination follows from the
  induction hypothesis and Lemmas M1 and M2. ∎

### 5.3 Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-ref), (H-less), (H-move),
> (H-buf) and (H-size). Then `merge_sort(B, e, bbuf, ebuf, less)` (when
> `M ≥ N`) and `merge_sort_left_buffer(B, e, bbuf, ebuf, less)` (when
> `M ≥ N/2`) terminate. If `N ≥ 1`, then with `a₀ := ŝ(x₀, 0, N)`:
> 1. **refinement:** `x_f[k] = v (sort a₀) k` for every `k < N`;
> 2. **comparisons:** the calls to `less` are, in order and with the same
>    results, the comparisons `Tr(a₀, N, 0)` of `sort a₀`, at the positions of
>    Lemma TD.2.
>
> Consequently, for every `N`:
> 3. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 4. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 5. **frame:** no element outside `[B, B+N)` and the buffer slots `0..N`
>    (`merge_sort`) or `0..N/2` (`merge_sort_left_buffer`) is modified. The
>    contents of these slots on return are unspecified.

*Proof.*
- *Entry.* The sort builds `ops`, which by Lemma W gives `ops.less` the value
  of `less`, together with four empty objects. It then calls
  `top_down_merge_sort(B, std::ranges::next(B, e), …)`, which is the
  iterator `B + N` (H-iter), with `ops.ops()` (Lemma O).
- *`N = 0` or `N = 1`.* The call returns at once, writes nothing, and calls
  `less` zero times. Items 3 to 5 hold trivially. When `N = 1`,
  `sort a₀ = sort_impl a₀ 1 = a₀` because `len a₀ < 2`. So items 1 and 2 hold
  too.
- *Refinement and comparisons.* `sort a₀ = sort_impl a₀ (len a₀)`, and
  `len a₀ = N`. Lemma TD applies with `lo = 0`, `n = N`, `a = a₀` and
  `f = N`, and gives items 1 and 2.
- *Correctness.* Lemma P makes `(A, leb)` a `TotalPreorder`, so
  `sort_is_correct` applies to `a₀`. Write `s := sort a₀`.
  - Item 3: `sorted s` gives `leb (v s i) (v s j)` for `i ≤ j < N`, which is
    `¬lt(x_f[j], x_f[i])` by item 1.
  - Item 4: the permutation `p` of `sort_correct_seq` has `len p = N`, values
    below `N` and is injective on `0..N`, and `v a₀ k = v s (v p k)`. For
    `k < N` this is `x₀[k] = x_f[v p k]`.
  - Item 5 is Lemma TD.3 together with the buffer frames of Lemmas M1 and M2.
    By Lemma B, the slots used are `0..n'` with `n' ≤ N`, or `0..n'/2` with
    `n'/2 ≤ N/2`.
- *Exit.* Destroying `ops` destroys `less*` and empty objects, which returns
  normally and changes no element (H-less.5). ∎

`equal_after_seq a₀ (sort a₀)` from `sort_is_correct` is about the padding
and plays no role in the C++ statement. As in `shell-proofs.md`, the C++ frame
is a separate fact (item 5).

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemmas C1 and C2 (valid positions, the buffer disjoint from the range, hence the moves in W3, W5 and the tails between distinct positions) |
| (H-iter) | the loop tests and cursors of §3; `mid = b + len/2`, `std::ranges::next(B, e) = B + N`, and the dispatch tests of Lemma B |
| (H-ref) | Lemma W: `*i`, `*j` read the values at the positions |
| (H-less.1), (H-less.5) | Lemma W, hence rows 3 and 4: the C++ test is `lt(v a2 c2, v a1 c1)` |
| (H-less.2) | Lemma W: comparisons change nothing; the frames |
| (H-less.3) | Lemma P: the `TotalPreorder` instance that `merge` and `sort` need, and `sort_is_correct` |
| (H-less.4) | termination |
| (H-move) | Lemma V: every move of §3 and §4, the live/dead bookkeeping of Lemmas C1 and C2 |
| (H-buf) | buffer slots can be assigned to; values keep their `A` value through the buffer, which Lemma C2.2 and row 3 of §4.2 need |
| (H-size) | Lemma B: the buffer branch is taken, and the merges have the buffer slots they need |

As for shell sort, the step correspondence of each merge holds for any
deterministic `less` without side effects on the elements. The strict weak
order is needed to make `leb` a total preorder, so that `merge` and `sort`
can be stated, and to turn "implements `sort`" into "sorts".

### 6.2 Details of the code that carry the correspondence

- **The test is `iter_less(i2, i1)`,** that is `less(right, left)`: the
  right element is taken only if it is strictly less. By (K), that is the
  negation of `v a1 i1 ≼? v a2 i2`. A test `less(left, right)`, taking the
  left element only when it is strictly less, would take the right element
  among equivalent elements. The result would still be sorted, but it would
  not be stable, and it would not be `merge`. The argument order also explains
  why `merge_sortable` only asks for `indirect_strict_weak_order<Less, I, J>`
  and not `<Less, J, I>`: `merge_left_buffer` always passes the range element
  first and the buffer element second.
- **The split is `b + len/2`,** which is `mid := (len a)/2` of `sort_impl`.
  The left half is the shorter one when `len` is odd, in both.
- **The fuel never stops the model early.** `sort` passes `len a`. By
  Lemma Fu, every recursive call gets at least its length. `merge` gets
  exactly `len a1 + len a2`, the number of output positions. So the only
  exits of the model are `len a < 2` and the end of the merge, as in the C++
  code.
- **The tails need no comparison.** When one run is exhausted, the model
  still makes one step per remaining element (Lemma T). The C++ code makes
  either nothing (the rest of the right run is already in place, in both
  merges) or bulk moves. This is the "Once a run is exhausted, the steps of
  the model that don't compare are bulk moves" of the comment of
  `merge_with_buffer`.
- **The guard `m != e`** in `merge_with_buffer_indirect` prevents
  `iter_move(--d, --s)` with `d == s` when the right run is empty. In the
  sorts both runs are nonempty (Lemma Fu), so the guard is only needed for
  direct calls.
- **No overtaking in `merge_left_buffer`** (Lemma C2.3): the output cursor
  stays strictly below the unread part of the right run while the buffer is
  not exhausted. This is why `len1` buffer slots are enough, and why the merge
  never moves an element onto itself.

### 6.3 Counts

Each merge loop iteration makes exactly one comparison. The loop ends as
soon as one run is exhausted, while the other still has an element. So a
merge of `n` elements with nonempty runs makes `L ≤ n - 1` comparisons, and
the model makes the same `L`. The subranges at one depth of the recursion are
disjoint, and the depth of the merges is at most `⌈log₂ N⌉ - 1`. So

```
#comparison ≤ Σ_merges (n' - 1) ≤ N⌈log₂ N⌉
```

That is the bound in the comment of `merge_sort`, and the same bound holds
for `merge_sort_left_buffer`.

From the tail analysis, the moves of one merge are:

| | right run exhausted first | left run exhausted first |
|---|---|---|
| `merge_with_buffer` | `L + (n - L) + L = n + L` | `L + L = 2L` |
| `merge_left_buffer` | `len1 + L + (n - L) = len1 + n` | `len1 + L` |

So `#move ≤ 2n` and `#move ≤ 2 len1 + len2`, as the comments say.

**Empirical check.** `tools/sort_lab` runs the `_indirect` versions with
counting and tracing `less` and `move`. Its traces name buffer slot `k` as
index `N + k`. A literal Python transcription of `merge_impl` and `sort_impl`,
recording `Tr(a₀, N, 0)` at the positions of Lemma TD.2, gives the same
comparison traces, position by position, on `data/numbers_10.txt`,
`numbers_100.txt`, `numbers_1000.txt` and `numbers_10000.txt`. The move
counts of the table above also match:

| file | `N` | #comparison (both) | #move `merge_sort` | #move `merge_sort_left_buffer` |
|---|---|---|---|---|
| `numbers_10.txt` | 10 | 22 | 47 | 40 |
| `numbers_100.txt` | 100 | 543 | 1142 | 915 |
| `numbers_1000.txt` | 1000 | 8694 | 17975 | 14213 |
| `numbers_10000.txt` | 10000 | 120105 | 245389 | 189892 |

### 6.4 The `_indirect` versions

`merge_sort_indirect` and `merge_sort_left_buffer_indirect` run the same
recursion, with `merge_ops{iter_less, iter_move, …}` built from their own
by-value parameters instead of `value_merge_ops`. §2 to §5 apply once
Lemmas W and V are replaced by hypotheses about the caller's `iter_less` and
`iter_move`.

These hypotheses come from the comment of `merge_indirect_ops`, not from its
concepts, which are only `invocable`:

- "`iter_less(p, q)` compares `*p` and `*q`" must be read as: it returns
  `r(*p, *q)` for a strict weak order `r`, and with `lt := r` this is the
  content of Lemma W;
- "`iter_move(p, q)` moves `*q` into `*p`" is (H-move);
- "it is never called with `p == q`" is a guarantee of the merges, not a
  hypothesis, and Lemmas C1.4, C2.5 and the tail analysis prove it.

As in `shell-proofs.md` §6.4, the frames, the normal returns, and the
harmlessness of copying the function objects are additional assumptions.
Effects outside the elements, such as the counters and the trace of
`sort_lab`, are allowed. The swap, save and load operations are passed but
never called under (H-size) (Lemma O).

### 6.5 What is not covered

- **Smaller buffers.** If `M < N` for `merge_sort`, or `M < N/2` for
  `merge_sort_left_buffer`, the top merges dispatch to
  `merge_inplace_indirect`. That function compares by binary searches
  (`lower_bound_indirect`, `upper_bound_indirect`), not in the order of
  `merge_impl`. The result is still `merge a1 a2`, because a stable merge is
  unique. But the comparisons differ as soon as the merge has more than 2
  elements: for 2 elements, `merge_inplace_impl` makes the single comparison
  `iter_less(m, b)`, which is the model's. So the comparison part of the
  refinement no longer holds in general. The thresholds are sharp. The top
  merge has `n' = N` and `len1 = N/2`, so a buffer of `N - 1` (resp.
  `N/2 - 1`) slots already sends it in place.
- **`merge_sort_stack`** makes the same merges in the same order as
  `merge_sort`. Its binary counter of runs needs its own invariant, which
  is proved in `merge-stack-proofs.md`, together with the refinement of
  `sort` when `M ≥ N`.
- **`merge_sort_hybrid`, `merge_sort_adaptive`, `merge_sort_parallel` and
  `merge_sort_parallel_unbalanced`**
  make comparisons that the model does not make: insertion merges, the
  early-exit test, and block sorting. They do not claim to refine `sort`.
