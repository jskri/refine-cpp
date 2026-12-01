Note: LLM-generated file

# Refinement proof: `insertion_sort_swap` implements `sort`

This document argues informally that `insertion_sort_swap` in `include/refine/insertion_sort.hpp`
implements `sort` from `models/sorts/Insertion.v`. The argument is a
step-by-step refinement. Section 2 turns `sort` into a small-step machine.
Section 4 gives an abstraction function from C++ states to machine
configurations, and checks that every C++ step is either exactly one machine
step or a stuttering step, which leaves the abstract configuration unchanged.
Section 5 combines this with `sort_is_correct` from
`models/sorts/InsertionProofs.v`, so the C++ function inherits sortedness,
permutation and frame.

`insertion_sort_swap_indirect` is discussed in §6.3. `insertion_sort_move`
and `insertion_sort_move_indirect` are covered in `insertion-move-proofs.md`,
which reuses §1 and §2.

## 0. The two programs and conventions

### 0.1 C++ (`insertion_sort_swap` in `include/refine/insertion_sort.hpp`)

```cpp
// precondition: bounded_range(b, e)
template<std::bidirectional_iterator I,
         std::indirect_strict_weak_order<I> Less>
  requires std::permutable<I>
void insertion_sort_swap(I b, I e, Less less) {
  if (b == e) return;
  for (I i = std::next(b); i != e; ++i) {
    for (I j = i; j != b;) {
      I j1 = std::prev(j);
      if (! less(*j, *j1)) break;
      std::ranges::iter_swap(j, j1);
      j = j1;
    }
  }
}
```

The header's version is more general: `e` may be a sentinel `S` instead of
an `I`, `less` has a default, and there is a range overload. This document
covers the iterator version above, with `S = I` and an explicit `less`. The
default only supplies an argument, and the range overload forwards to the
iterator version, so they follow from it. The general sentinel case is not
covered.

### 0.2 Rocq (`models/sorts/Common.v`, `models/sorts/Insertion.v`)

`swap` is defined in `Common.v`:

```coq
Definition swap {A : Type} (a : ℕ → A) (i i' : ℕ) : ℕ → A :=
  λ k, if k =? i  then a i' else
       if k =? i' then a i  else
       a k.
```

The sort is defined in `Insertion.v`, inside `Section Spec` with
`Context {A : Type} `{TotalPreorder A}`:

```coq
Fixpoint insert_before (a : ℕ → A) (i : ℕ) : ℕ → A :=
  match i with
  | O => a
  | S i' =>
    if ! (a i' ≼? a i) then
      insert_before (swap a i i') i'
    else
      a
  end.

Fixpoint sort_impl (a : ℕ → A) (i len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
    let a' := insert_before a i in
    sort_impl a' (i+1) len'
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  sort_impl a 1 (len-1). (* len-1=0 when len=0 by def of - on nats *)
```

`!` is notation for `negb` (`Notations.v`) and `x ≼? y` for `leb x y`
(`TotalPreorder.v`), so the test of `insert_before` is
`negb (leb (a i') (a i))`, the form used below.

`InsertionProofs.v` works in `Section Proofs` with
`Context {A : Type} `{TotalPreorder A}` and proves
`sort_is_correct : sort_correct (A:=A) sort`.

### 0.3 Notation

- `N` is `distance(b, e)`, and `N - 1` is truncated subtraction on naturals,
  as in `sort`.
- For an iterator `it` into `[b, e]`, `ι(it)` is `distance(b, it)`, its index.
- `x` is the current contents of the range: `x[k]` is the value `*(b+k)` for
  `k < N`. `x₀` is the contents on entry and `x_f` the contents on return.
- `swap` is the Rocq function of `Common.v`, always written applied,
  `swap a i i'`. The C++ code exchanges elements with `std::ranges::iter_swap`.
- `a..b` is the half-open interval `[a, b)` of naturals.

### 0.4 Hypotheses

These are the semantic requirements of the concepts in the signature, plus
the precondition comment.

- **(H-range)** `[b, e)` is a bounded range: `e` is reachable from `b` by
  `N` increments, and every `it` with `0 ≤ ι(it) < N` is dereferenceable.
- **(H-iter)** `I` models `bidirectional_iterator`. For iterators in `[b, e]`:
  `ι(++it) = ι(it)+1`, `ι(std::next(it)) = ι(it)+1`,
  `ι(std::prev(it)) = ι(it)-1` when `ι(it) ≥ 1`, after `it₁ = it₂`
  `ι(it₁) = ι(it₂)`, `it₁ == it₂ ⇔ ι(it₁) = ι(it₂)`, and copying, assigning,
  comparing, incrementing and decrementing iterators leaves `x` unchanged.
- **(H-ref)** For `0 ≤ ι(it) < N`, `*it` refers to element `ι(it)`: reading
  through it reads `x[ι it]`, and evaluating it leaves `x` unchanged. For
  `std::vector<int>::iterator`, `*it` is an `int&` and this is immediate. For
  proxy reference types it is an assumption about the proxy.
- **(H-less)** `Less` models `indirect_strict_weak_order<I>`, which is
  `indirect_strict_weak_order<I, I>` (the second argument defaults to the
  first). So, for iterators `p`, `q` with `ι p, ι q < N`,
  `less(*p, *q)`
  1. depends only on the values `x[ι p]` and `x[ι q]`. This is equality
     preservation (`regular_invocable`). Write `lt(u, v)` for the resulting
     mathematical function `A → A → bool`.
  2. does not modify its arguments (`regular_invocable`), does not modify
     any other element of the range, and does not modify any element outside
     the range. Effects on state that is not an element of the underlying
     sequence, such as the comparison counter of `counting_less` in
     `tests/test_insertion_sort.cpp`, are allowed.
  3. `lt` is a strict weak order: irreflexive, transitive, and incomparability
     (`¬lt(u,v) ∧ ¬lt(v,u)`) is transitive.
  4. returns normally: every call terminates and does not throw.
- **(H-iter-swap)** For iterators `p`, `q` with `ι p ≠ ι q`, both `< N`,
  `std::ranges::iter_swap(p, q)` changes `x` to `x'` where
  `x'[ι p] = x[ι q]`, `x'[ι q] = x[ι p]`, `x'[k] = x[k]` for every other `k`,
  leaves `p` and `q` unchanged, and modifies no element outside the range.
  Effects on state that is not an element of the underlying sequence, such as
  the swap counter of the `observed` element type in
  `tests/test_insertion_sort.cpp`, are allowed. Every call returns normally:
  it terminates and does not throw.

Only part of this is implied by the concepts and the precondition comment:

- (H-range) is the `bounded_range` precondition, and (H-iter) is the
  semantics of `bidirectional_iterator`.
- (H-less.1), (H-less.3), and "does not modify its arguments" in (H-less.2)
  are the semantic requirements of `indirect_strict_weak_order`, through
  `strict_weak_order` and `regular_invocable`.
- The exchange `x'[ι p] = x[ι q]`, `x'[ι q] = x[ι p]` in (H-iter-swap) is
  the semantics of `std::ranges::iter_swap`, which `std::permutable<I>` makes
  valid through `indirectly_swappable<I, I>`. An `iter_swap` found by
  argument-dependent lookup must exchange the values denoted by its
  arguments. Otherwise `iter_swap` is `ranges::swap(*p, *q)`, which exchanges
  them (it calls a `swap` found by argument-dependent lookup, which must
  exchange them too), or a move through a temporary.

The rest are additional assumptions:

- (H-ref) for proxy reference types (see above).
- The frame parts of (H-less.2): `less` modifies no element of the range
  other than its arguments, and no element outside the range.
  `regular_invocable` only restricts the arguments and the function object,
  so a `less` that writes through a captured pointer satisfies the concept.
- The frame parts of (H-iter-swap): `x'[k] = x[k]` for every other `k`, `p`
  and `q` are unchanged, and no element outside the range is modified.
  "Exchanges the values" says what happens to those two values, not that
  nothing else changes.
- (H-less.4) and the last sentence of (H-iter-swap): the conclusions above
  describe the effect of a call that returns, and §5 needs every C++ step to
  complete.

(H-iter-swap) is only stated for distinct positions: `insertion_sort_swap`
only ever swaps neighbours (Lemma C).

## 1. Instantiating the Rocq parameters

### 1.1 The element type and the preorder

Take `A` to be the set of values of `std::iter_value_t<I>`, and

```coq
leb u v := negb (lt v u)        (* u ≼ v  iff  not (v < u) *)
```

> **Lemma P.** Under (H-less.3), `leb` satisfies `leb_total` and `leb_trans`,
> so `(A, leb)` is an instance of `TotalPreorder`.

*Proof.* First, `lt` is asymmetric: `lt(u,v) ∧ lt(v,u)` gives `lt(u,u)` by
transitivity, which contradicts irreflexivity.

- `leb_total`: `leb u v ∨ leb v u` is `¬lt(v,u) ∨ ¬lt(u,v)`, which is
  `¬(lt(v,u) ∧ lt(u,v))`. That is asymmetry.
- Negative transitivity: `lt(w,u) → lt(w,v) ∨ lt(v,u)`. Suppose `lt(w,u)`,
  `¬lt(w,v)` and `¬lt(v,u)`.
  - If `lt(v,w)`, then `lt(v,w)` and `lt(w,u)` give `lt(v,u)`, a
    contradiction. So `w` and `v` are incomparable.
  - If `lt(u,v)`, then `lt(w,u)` and `lt(u,v)` give `lt(w,v)`, a
    contradiction. So `v` and `u` are incomparable.
  - By transitivity of incomparability, `w` and `u` are incomparable. This
    contradicts `lt(w,u)`.
- `leb_trans`: assume `leb u v` and `leb v w`, that is `¬lt(v,u)` and
  `¬lt(w,v)`. If `lt(w,u)`, negative transitivity gives `lt(w,v) ∨ lt(v,u)`,
  and both are excluded. So `¬lt(w,u)`, that is `leb u w`. ∎

The key identity used in §4 is

```
lt(x[q+1], x[q]) = negb (leb (x[q]) (x[q+1]))                     (K)
```

It holds by definition of `leb`, for any boolean `lt`. The right-hand side is
the test of `insert_before a (S q)`, with `i' := q`. The step correspondence
of §4 uses only (K), but Lemma P is still needed for the refinement:
`insert_before`, `sort_impl` and `sort` take a `TotalPreorder A` instance, so
Lemma S2, which links the machine of §2 to `sort`, only makes sense once
Lemma P supplies that instance. §5 uses Lemma P a second time, to apply
`sort_is_correct`.

### 1.2 The initial Rocq array

`a : ℕ → A` is total, while the C++ range has `N` elements. Fix a padding
value `pad`: `pad := x₀[0]` if `N > 0`, and any value of `A` if `N = 0`. If
`N = 0` and `A` is empty, there is no Rocq array at all. In that case the
C++ function runs one step (`b == e` is true) and returns without reading or
writing anything, and every conclusion of §5 is vacuous because `0..0` is
empty. From here on assume `pad` exists.

For contents `x`, the abstract array is

```
â(x) := λ k, if k <? N then x[k] else pad
```

and `a₀ := â(x₀)`.

## 2. Rocq small-step semantics

`sort` is a function, so to say "one Rocq step" we unfold its evaluation
into a transition system. Each transition is one unfolding (δ/ι-reduction)
of `insert_before` or `sort_impl`. Unfolding the non-recursive `sort` itself
is not counted as a step: the machine starts at `Outer(a₀, 1, N - 1)`.

**Configurations.**

- `Outer(a, i, len)` means that `sort_impl a i len` is being evaluated.
- `Ins(a, i, len, c)` means that `insert_before a c` is being evaluated as
  the `let a' := …` of `sort_impl a i len`. Here `c` is the current position
  of the element being inserted.
- `Done(a)` means that the result is `a`.

Write `t(a, c') := negb (leb (a c') (a (S c')))`. This is the test of
`insert_before a (S c')`.

**Transitions.**

| name | from | to | side condition |
|---|---|---|---|
| R1 | `Outer(a, i, S len')` | `Ins(a, i, S len', i)` | |
| R2 | `Ins(a, i, len, S c')` | `Ins(swap a (S c') c', i, len, c')` | `t(a, c') = true` |
| R3 | `Ins(a, i, S len', S c')` | `Outer(a, i+1, len')` | `t(a, c') = false` |
| R4 | `Ins(a, i, S len', 0)` | `Outer(a, i+1, len')` | |
| R5 | `Outer(a, i, 0)` | `Done(a)` | |

R1 is the `S len'` branch of `sort_impl` up to the `let a'`. R2 is the
`S i'` branch of `insert_before` with a true test, which makes the tail call.
R3 is the same branch with a false test, which returns `a`, followed by the
`let a' := a` and the tail call of `sort_impl`. R4 is the `O` branch of
`insert_before`, followed by the same tail call. R5 is the `O` branch of
`sort_impl`. The left-hand sides do not overlap, and the side conditions of
R2 and R3 are complementary, so the machine is deterministic.

> **Lemma S1.** `Ins(a, i, S len', c) →* Outer(insert_before a c, i+1, len')`.

*Proof.* Induction on `c`, generalizing `a`. For `c = 0`, one R4 step
reaches `Outer(a, i+1, len')`, and `insert_before a 0 = a`. For `c = S c'`:

- If `t(a, c') = true`, one R2 step gives `Ins(swap a (S c') c', i, S len', c')`.
  The induction hypothesis reaches
  `Outer(insert_before (swap a (S c') c') c', i+1, len')`. By the `S` branch
  with a true test, this is `Outer(insert_before a (S c'), i+1, len')`.
- If `t(a, c') = false`, one R3 step gives `Outer(a, i+1, len')`. By the `S`
  branch with a false test, `insert_before a (S c') = a`. ∎

> **Lemma S2 (adequacy).** `Outer(a, i, len) →* Done(sort_impl a i len)`.

*Proof.* Induction on `len`, generalizing `a` and `i`. For `len = 0`, one R5
step reaches `Done(a)`, and `sort_impl a i 0 = a`. For `len = S len'`:

- R1 goes to `Ins(a, i, S len', i)`.
- Lemma S1 goes to `Outer(insert_before a i, i+1, len')`.
- The induction hypothesis reaches `Done(sort_impl (insert_before a i) (i+1) len')`.
  By the `S` branch of `sort_impl` this is `Done(sort_impl a i (S len'))`. ∎

**Corollary.** `Outer(a₀, 1, N - 1) →* Done(sort a₀ N)`, because
`sort a₀ N = sort_impl a₀ 1 (N - 1)` by definition. Since the machine is
deterministic, this is the only maximal run from `Outer(a₀, 1, N - 1)`.

> **Lemma M (machine invariant).** Let `N⁺ := 1 + (N - 1)`, which is `N` if
> `N > 0` and `1` if `N = 0`. Every configuration reachable from
> `Outer(a₀, 1, N - 1)` satisfies:
> - `Outer(a, i, len)`: `i ≥ 1` and `i + len = N⁺`;
> - `Ins(a, i, len, c)`: `i ≥ 1`, `i + len = N⁺`, `len ≥ 1` and `c ≤ i`.
>   In particular `i < N⁺`, so `N > 0`, `N⁺ = N` and `c ≤ i < N`;
> - in every configuration, `a k = pad` for all `k ≥ N`.

*Proof.* Initially `i = 1` and `1 + (N - 1) = N⁺`, and `a₀ k = pad` for
`k ≥ N` by definition of `â`.

- R1: `c = i ≤ i`, and `len = S len' ≥ 1`.
- R2: `c' < S c' ≤ i`. `swap a (S c') c'` changes only positions `S c'` and
  `c'`, which are both `≤ i < N`, so the padding is kept.
- R3, R4: `(i+1) + len' = i + S len' = N⁺`, and `i + 1 ≥ 1`.
- R5: nothing changes. ∎

So the machine only reads (in R2 and R3) and writes (in R2) positions `< N`.

## 3. C++ small-step semantics

A C++ state is a program point together with `x` and the indices `ι(i)`,
`ι(j)`, `ι(j1)` of the live iterators. The program points are the following.

| point | about to execute |
|---|---|
| P0 | test `b == e` (entry) |
| P1 | `I i = std::next(b)` |
| P2 | outer test `i != e` |
| P3 | `I j = i` |
| P4 | inner test `j != b` |
| P5 | `I j1 = std::prev(j)` |
| P6 | condition `less(*j, *j1)` |
| P7 | `std::ranges::iter_swap(j, j1)` (the condition was true) |
| P8 | `j = j1` |
| P9 | `++i` |
| P10 | return |

A step is the execution of the statement or expression at one program point.
The control flow is:

- P0 → P10 if `b == e`, else P0 → P1; P1 → P2;
- P2 → P3 if `i != e`, else P2 → P10; P3 → P4;
- P4 → P5 if `j != b`, else P4 → P9 (the inner loop exits);
- P5 → P6;
- P6 → P7 if `less(*j, *j1)`, else P6 → P9 (`break`);
- P7 → P8 → P4 (end of the body; the inner `for` has no increment);
- P9 → P2.

When control leaves the body of the inner loop (P6 → P9 and P8 → P4), `j1`
goes out of scope. By (H-iter) this does not change `x`.

> **Lemma C (C++ invariant).** If `N > 0`, then in every reachable state:
> - P1: `N ≥ 1`.
> - P2: `1 ≤ ι(i) ≤ N`.
> - P3, P9: `1 ≤ ι(i) < N`.
> - P4: `0 ≤ ι(j) ≤ ι(i) < N`.
> - P5: `1 ≤ ι(j) ≤ ι(i) < N`.
> - P6, P7, P8: as P5, and `ι(j1) = ι(j) - 1`.
> - P7: also `lt(x[ι j], x[ι j1])`.
>
> In particular `std::prev(j)` at P5 is applied to an iterator with
> `ι(j) ≥ 1`, so it is valid, and the dereferences `*j` and `*j1` at P6 are
> in range, so (H-range) makes them valid. The iterators whose elements are
> passed to `less`, and the iterators passed to `iter_swap`, denote
> neighbours `ι(j) - 1` and `ι(j)`, which are distinct.

*Proof.* Induction on the length of the execution: we show that each step
of §3 leads from a state satisfying the invariant to one that does. The
index facts come from (H-iter). `less` is not given any iterator, and
`iter_swap` leaves its arguments unchanged (H-iter-swap), so they cannot
break an index fact.

- P0 → P1: the test `b == e` is false, so `N ≥ 1`.
- P1 → P2: `ι(i) = ι(b) + 1 = 1 ≤ N`.
- P2 → P3: the test `i != e` is true, so `ι(i) ≠ N`, and with `ι(i) ≤ N`
  this gives `ι(i) < N`.
- P3 → P4: `ι(j) = ι(i)`.
- P4 → P5: the test `j != b` is true, so `ι(j) ≥ 1`.
- P4 → P9, P6 → P9: `i` is unchanged, so P9 inherits `1 ≤ ι(i) < N`.
- P5 → P6: `ι(j) ≥ 1`, so `std::prev(j)` gives `ι(j1) = ι(j) - 1`.
- P6 → P7: the condition `less(*j, *j1)` was true, and by (H-ref) and
  (H-less.1) it is `lt(x[ι j], x[ι j1])`. By (H-less.2), `x` is unchanged.
- P7 → P8: `j` and `j1` are unchanged (H-iter-swap).
- P8 → P4: `ι'(j) = ι(j1) = ι(j) - 1`, which is `≥ 0` and `< ι(i)`.
- P9 → P2: `ι(i) < N`, so `++i` gives `ι'(i) = ι(i) + 1 ≤ N`, and
  `ι'(i) ≥ 1`.

The consequences follow directly: `std::prev(j)` at P5 is applied with
`ι(j) ≥ 1`, and `*j`, `*j1` at P6 with `ι(j1) < ι(j) < N`. ∎

## 4. Abstraction function and step correspondence

### 4.1 The abstraction function α

Write `â` for `â(x)` with the current contents `x`.

| point | α(state) |
|---|---|
| P0, P1 | `Outer(â, 1, N - 1)` |
| P2, P3 | `Outer(â, ι i, N - ι i)` |
| P4, P5, P6, P7 | `Ins(â, ι i, N - ι i, ι j)` |
| P8 | `Ins(â, ι i, N - ι i, ι j1)` |
| P9 | `Outer(â, ι i + 1, N - ι i - 1)` |
| P10 | `Done(â)` |

The Rocq position `c` of the element being inserted is `ι(j)`, except at
P8: there `iter_swap` has already moved the element to `ι(j1)`, but `j` has
not been updated yet. Using `ι(j1)` at P8 is what makes `j = j1` a stutter.

The comparison at P6 decides between R2 and R3. A false result ends the
insertion, so it is the R3 step itself. A true result does not change `x`,
so it stutters, and the following `iter_swap`, which does change `x`, is the
R2 step. At P9 the insertion is over, so α shows the post-R3/R4 index
`ι i + 1` even though `++i` has not yet run.

### 4.2 Step table

`x'` and `ι'` are the values after the step. A step not marked R1 to R5 is
a stutter: we check `α(post) = α(pre)`. A step marked Rn is checked against
the transition `α(pre) →Rn α(post)`.

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | P0 → P1: `b == e` is false | stutter | test only; gives `N > 0` |
| 2 | P0 → P10: `b == e` is true | **R5** | see below |
| 3 | P1 → P2: `I i = std::next(b)` | stutter | `ι' i = 1`, so `α(P2) = Outer(â, 1, N - 1) = α(P1)` |
| 4 | P2 → P3: `i != e` is true | stutter | test only; gives `ι i < N` |
| 5 | P2 → P10: `i != e` is false | **R5** | see below |
| 6 | P3 → P4: `I j = i` | **R1** | see below |
| 7 | P4 → P5: `j != b` is true | stutter | test only; gives `ι j ≥ 1` |
| 8 | P4 → P9: `j != b` is false | **R4** | see below |
| 9 | P5 → P6: `I j1 = std::prev(j)` | stutter | `ι j` unchanged, and α at P6 does not mention `j1` |
| 10 | P6 → P7: `less(*j, *j1)` is true | stutter | `x' = x` by (H-ref) and (H-less.2); iterators unchanged |
| 11 | P6 → P9: `less(*j, *j1)` is false | **R3** | see below |
| 12 | P7 → P8: `std::ranges::iter_swap(j, j1)` | **R2** | see below |
| 13 | P8 → P4: `j = j1` | stutter | `ι' j = ι j1`, so `α(P4) = Ins(…, ι j1) = α(P8)` |
| 14 | P9 → P2: `++i` | stutter | `ι' i = ι i + 1`, so `α(P2) = Outer(â, ι i + 1, N - ι i - 1) = α(P9)` |

In every stutter row, `x' = x`. Rows 1, 3, 4, 7, 9, 13 and 14 are iterator
operations, which leave `x` unchanged by (H-iter). Row 10 dereferences `j`
and `j1`, which leaves `x` unchanged by (H-ref), and calls `less`, covered by
(H-less.2).

**Rows 2 and 5 (R5).** In row 2, `b == e` gives `N = 0` (H-iter), so
`α(P0) = Outer(â, 1, 0)`. In row 5, `i != e` is false, so `ι i = N` and
`α(P2) = Outer(â, N, 0)`. In both cases R5 gives `Done(â)`, which is
`α(P10)` because `x' = x`.

**Row 6 (R1).** Before the step, `α = Outer(â, ι i, N - ι i)` and
`ι i < N` (Lemma C), so `N - ι i = S len'` with `len' = N - ι i - 1`. After
the step, `ι j = ι i` and nothing else changes, so
`α(P4) = Ins(â, ι i, S len', ι i)`. This is the R1 target.

**Row 8 (R4).** The test is false, so `ι j = 0` (H-iter) and
`α(P4) = Ins(â, ι i, N - ι i, 0)`. Since `ι i < N` (Lemma C),
`N - ι i = S len'` with `len' = N - ι i - 1`. R4 gives
`Outer(â, ι i + 1, len')`, which is `α(P9)` because nothing changes.

**Row 11 (R3).** Let `p := ι i` and `q := ι j1`. By Lemma C,
`ι j = q + 1` and `q + 1 ≤ p < N`. So
`α(P6) = Ins(â, p, S len', S q)` with `len' = N - p - 1`, and the R3 side
condition is `t(â, q) = negb (leb (â q) (â (q+1))) = false`. Since
`q, q + 1 < N`, `â q = x[q]` and `â (q+1) = x[q+1]`. By (H-ref) and
(H-less.1) the C++ condition is `lt(x[q+1], x[q])`, which is `t(â, q)` by
(K). It is false, so the side condition holds. By (H-less.2), `x' = x`. The
R3 target is `Outer(â, p + 1, len')`, which is `α(P9)`.

**Row 12 (R2).** With `p`, `q` as above, Lemma C at P7 gives
`ι j = q + 1`, `ι j1 = q`, `q + 1 ≤ p < N` and `lt(x[q+1], x[q])`. So
`α(P7) = Ins(â(x), p, N - p, S q)`, and by (K) the R2 side condition
`t(â(x), q) = true` holds. The R2 target is
`Ins(swap (â(x)) (S q) q, p, N - p, q)`. After the step, control is at P8
with `ι j1 = q` (unchanged by `iter_swap`) and contents `x'`, so
`α(P8) = Ins(â(x'), p, N - p, q)`. It remains to show
`â(x') = swap (â(x)) (q+1) q` pointwise. Unfold
`swap a (q+1) q k = if k =? q+1 then a q else if k =? q then a (q+1) else a k`
and fix `k`. (H-iter-swap) applies to `j` and `j1` because
`ι j = q + 1 ≠ q = ι j1`.

- `k ≥ N`: both sides are `pad`, because `q < q + 1 < N`.
- `k = q + 1`: `swap` gives `â(x) q = x[q]`, and (H-iter-swap) gives
  `x'[q+1] = x[ι j1] = x[q]`.
- `k = q`: `swap` gives `â(x) (q+1) = x[q+1]`, and (H-iter-swap) gives
  `x'[q] = x[ι j] = x[q+1]`.
- any other `k < N`: `swap` gives `x[k]`, and (H-iter-swap) gives
  `x'[k] = x[k]`.

> **Lemma R (refinement).** If `σ → σ'` is a C++ step between reachable
> states, then either `α(σ') = α(σ)`, or `α(σ) → α(σ')` is exactly one of
> R1 to R5.

*Proof.* The rows of §4.2 cover every step allowed by the control flow of §3
at every point, and each row was checked above. Lemma C is stated for
`N > 0`. The only step reachable when `N = 0` is row 2, which does not use
it. ∎

## 5. Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-ref), (H-less) and
> (H-iter-swap), and that `pad` exists (§1.2). Then `insertion_sort_swap(b, e, less)`
> terminates, and `x_f[k] = sort a₀ N k` for every `k < N`. Consequently:
> 1. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 2. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 3. **frame:** no element outside `[b, e)` is modified.

*Proof.*

*Simulation.* Take any C++ execution `σ₀ → σ₁ → …` starting at P0 with
contents `x₀`. Then `α(σ₀) = Outer(a₀, 1, N - 1)`. By Lemma R, the sequence
`α(σ₀), α(σ₁), …`, with repeated entries merged, is a run of the Rocq machine
from `Outer(a₀, 1, N - 1)`. Merging loses no machine step, because no
transition of §2 leaves the configuration unchanged. R1, R3, R4 and R5 change
its kind (`Outer`, `Ins` or `Done`), and R2 lowers `c`. So two equal
consecutive entries always come from a stutter step. By determinism and the Corollary to Lemma S2,
that run is a prefix of the unique run ending in `Done(sort a₀ N)`.

*Termination.* The Rocq run is finite (Lemma S2). Along the C++ execution,
there are at most 4 consecutive stutter steps: the longest chain is
P8 → P4 → P5 → P6 → P7. The other chains are P0 → P1 → P2 → P3 and
P9 → P2 → P3, with 3 and 2 steps. Also, every C++ state other than P10 has
an enabled step that completes: the control flow is total, every dereference
and decrement is valid by Lemma C, and the `less` and `iter_swap` calls
return normally by (H-less.4) and (H-iter-swap). So the C++ execution is
finite, and its final state is at P10. P10 is the only point whose image is a `Done`
configuration. Hence `α(σ_final) = Done(â(x_f))`, so `â(x_f) = sort a₀ N`.
For `k < N` this is `x_f[k] = sort a₀ N k`.

*Correctness.* Lemma P makes `(A, leb)` a `TotalPreorder`, so
`sort_is_correct` from `InsertionProofs.v` applies to `a₀` and `N`. Write
`s` for `sort a₀ N`.

1. `sorted_until N s`: for `i ≤ j < N`, `leb (s i) (s j) = true`, that is
   `¬lt(x_f[j], x_f[i])`.
2. `∃ p, permutation_until N p a₀ s`: `p` maps `0..N` into `0..N`
   injectively, and `a₀ k = s (p k)` for `k < N`. Since `p k < N`, this is
   `x₀[k] = x_f[p k]`. An injective map of `0..N` into itself is a bijection,
   so `x_f` is a rearrangement of `x₀`.
3. `equal_after N a₀ s` only says the padding is kept, which is also Lemma M.
   The C++ frame property is separate: by (H-iter), (H-ref), (H-less.2) and
   (H-iter-swap), no C++ step writes outside `[b, e)`. ∎

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemma C (valid dereferences); termination |
| (H-iter) | the index arithmetic in rows 3, 6, 9, 13, 14; tests in rows 1, 2, 4, 5, 7, 8; `x' = x` in the iterator rows |
| (H-ref) | rows 10 and 11: `less` sees the elements at `q + 1` and `q`; `x' = x` in row 10 |
| (H-less.1) `less` is a function of the values | the P7 fact of Lemma C; rows 11 and 12: the C++ test is `lt(x[q+1], x[q])` |
| (H-less.2) `less` does not modify the range, and no element outside it | rows 10 and 11: `x' = x`; the frame in §5 |
| (H-less.3) strict weak order | Lemma P: the `TotalPreorder` instance needed to state `sort` (Lemma S2), and `sort_is_correct` in §5 |
| (H-less.4) `less` returns normally | termination in §5 |
| (H-iter-swap) exchanges distinct positions, no other effect, returns normally | Lemma C (P7 → P8); row 12, the frame and termination in §5 |

So the step correspondence (Lemma R) between the C++ code and the machine of
§2 holds for any deterministic, side-effect-free `less`. The
strict-weak-order requirement is used twice. It makes `leb` a
`TotalPreorder`, which is needed before the machine can be identified with
`sort` at all (Lemma S2), so it is needed for "implements `sort`". Through
`sort_is_correct`, it then turns "implements `sort`" into "sorts".

Two details of the C++ code carry the correspondence:

- The test is `less(*j, *j1)`, that is "the left neighbour is strictly
  greater", which is `negb (leb (a i') (a i))` by (K). A non-strict test
  would swap equal elements: the result would still be sorted, but it would
  not be `sort`, which keeps equivalent elements in their original order.
- Reaching `j == b` ends the insertion without a call to `less`, exactly
  like the `O` branch of `insert_before` (R4).

The interface constraints match the calls, up to value category. `Less` is
constrained through `indirect_strict_weak_order<I, I>`, which checks calls
on `Less&` with `iter_reference_t<I>` arguments. These are exactly the calls
`less(*j, *j1)`, since `*j` has type `iter_reference_t<I>`. `std::permutable<I>`
requires `indirectly_swappable<I, I>`, which checks `ranges::iter_swap` on
lvalues of type `I const`, while the code calls it on lvalues of type `I`.
The two can only differ for an `iter_swap` found by argument-dependent
lookup that is overloaded differently for `I&` and `I const&`.

### 6.2 Step counts

The correspondence also gives the exact counts behind the comment above the
function. Every R2 or R3 step is one `less` call, and every R2 step is one
`iter_swap` call. R4 steps make no call. Each of the `N - 1` insertions ends with
exactly one R3 or R4 step.

- Best case (already sorted): each insertion is a single R3 step, so
  `N - 1` comparisons and no swaps.
- Worst case (strictly decreasing): the insertion at `i` is `i` R2 steps
  followed by R4, so `1 + 2 + … + (N-1) = N(N-1)/2` comparisons and as many
  swaps.

In general `#comparison = #swap + #R3`, with `#R3 + #R4 = N - 1`. For
example, on `data/numbers_10.txt` (`27 76 31 44 55 64 91 3 76 30`),
`insertion_sort_swap` makes 27 comparisons and 19 swaps:
8 insertions end with R3 and 1 with R4. That one is the value 3, which is
moved to the front.

### 6.3 `insertion_sort_swap_indirect`

`insertion_sort_swap_indirect` has the same loops, with two changes:
`less(j, j1)` instead of `less(*j, *j1)`, and `swap(j, j1)` instead of
`std::ranges::iter_swap(j, j1)`. So §2 to §5 apply unchanged once (H-less)
and (H-iter-swap) are replaced by hypotheses about the caller's `less` and
`swap`.

These hypotheses come from elsewhere. The constraints are only
`std::invocable<IndirectLess&, I, I>` and
`std::invocable<IndirectSwap&, I, I>`, which do not require equality
preservation. So
(H-less.1) and (H-less.3) come from the precondition
`less(p, q) == r(*p, *q)` for a strict weak order `r`, with `lt := r`, and
the exchange part of (H-iter-swap) comes from the precondition
"`swap(p, q)` exchanges `*p` and `*q`". The self-swap half, "`swap(p, p)` is
a no-op", is not used: the two positions are always the neighbours
`ι(j) - 1` and `ι(j)` (Lemma C). As in `selection-proofs.md` §6.3, the frame
of `less` (it is given iterator copies, and may write through them), the
frame of `swap`, the fact that neither changes the caller's `j` and `j1`
(true for any callee, because iterators are passed by value), the normal
returns, and copying and destroying the two function objects without
touching an element are additional assumptions. Effects outside the
sequence, such as the counters and trace output of `tools/sort_lab`, are
allowed.

The constraints check calls on lvalue function objects, as the code makes
them, but with rvalue `I` arguments, while the code passes the lvalues `j`
and `j1`. The two can only differ for a callable overloaded on the value
category of its arguments.

A literal Python transcription of `insert_before` and `sort_impl` gives the
comparison trace of `insertion_sort_swap_indirect`, position by position and
with the same results, and its final contents, on the inputs listed in
`insertion-move-proofs.md` §6.3.

