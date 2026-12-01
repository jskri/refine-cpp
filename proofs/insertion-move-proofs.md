Note: LLM-generated file

# Refinement proof: `insertion_sort_move` implements `sort`

This document argues informally that `insertion_sort_move` in
`include/refine/insertion_sort.hpp` implements `sort` from
`models/sorts/Insertion.v`, as its comment claims: "same comparisons in the
same order, only the moves differ (the swaps of an `insert_before` are
replaced by a rotation through the temporary)".

The method is that of `insertion-proofs.md`, and the Rocq side is reused
from there unchanged: the instance of §1 (Lemma P, the identity (K)) and the
machine of §2 (rules R1 to R5, Lemmas S1, S2 and M). What changes is the C++
side. The element being inserted no longer moves through the range by swaps:
it waits in the temporary `v` while the greater elements are shifted to the
right, and the position it would occupy, the *hole*, holds a moved-from
object. The abstraction function of §4 puts `v` back into the hole. With
that, every shift is exactly one swap of `insert_before` (R2), and every
other C++ step is either one of R1, R3, R4, R5 or a stutter.

`insertion_sort_move_indirect` is discussed in §6.4.

## 0. The program and conventions

### 0.1 C++ (`insertion_sort_move` in `include/refine/insertion_sort.hpp`)

```cpp
// precondition: bounded_range(b, e)
template<std::bidirectional_iterator I,
         std::sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::indirectly_movable_storable<I, I>
void insertion_sort_move(I b, S e, Less less = {}) {
  if (b == e) return;
  for (I i = std::next(b); i != e; ++i) {
    I j = std::prev(i);
    if (! less(*i, *j)) continue;
    std::iter_value_t<I> v = std::ranges::iter_move(i);
    I hole = i;
    do {
      *hole = std::ranges::iter_move(j);
      hole = j;
    } while (hole != b && less(v, *--j));
    *hole = std::move(v);
  }
}
```

As in `insertion-proofs.md` §0.1, this document covers the iterator version
with `S = I` and an explicit `less`. The default and the range overload
follow from it. The general sentinel case is not covered.

### 0.2 Rocq

`swap`, `insert_before`, `sort_impl` and `sort` are those of
`insertion-proofs.md` §0.2.

### 0.3 Notation

As in `insertion-proofs.md` §0.3, plus:

- `p := ι(i)` is the position being inserted, and `c := ι(hole)`.
- A position of the range is *dead* when its object was moved from and has
  not been assigned since. Its value is unspecified, and the proof never
  reads it. A position that is not dead is *live*. `v`, once initialized,
  holds a value of `A` (§1).
- `x[d ↦ u]` is `x` with position `d` replaced by `u`. It is used with `d`
  the dead position and `u` the value of `v`, so it names live values only.

### 0.4 Hypotheses

(H-range), (H-iter) and (H-ref) are those of `insertion-proofs.md` §0.4.
The others are:

- **(H-less)** `Less` models `indirect_strict_weak_order<I>`. Two call forms
  occur: `less(*p, *q)` for iterators `p`, `q` at live positions `< N`, and
  `less(v, *q)` for the lvalue `v` and `q` at a live position `< N`. Each
  call
  1. depends only on the values of its two arguments. Write `lt(u, w)` for
     the function `A → A → bool` computed by the first form. The second
     form computes the same function: `less(v, *q) = lt(u, x[ι q])` when `v`
     holds `u`;
  2. does not modify its arguments, any other element of the range, or any
     element outside the range. Effects on other state, such as a
     comparison counter, are allowed;
  3. `lt` is a strict weak order;
  4. returns normally.
- **(H-out)** For `p` at a live position `< N`, the initialization
  `std::iter_value_t<I> v = std::ranges::iter_move(p)` gives `v` the value
  `x[ι p]`, makes position `ι p` dead, changes no other element of the
  range and no element outside it, and returns normally.
- **(H-shift)** For `p`, `q` at different positions `< N`, `q` live,
  `*p = std::ranges::iter_move(q)` leaves the value `x[ι q]` at position
  `ι p`, which becomes live, makes position `ι q` dead, changes no other
  element of the range and no element outside it, and returns normally.
  `p` may be dead.
- **(H-in)** For `p` at a position `< N` (dead or live),
  `*p = std::move(v)` leaves the value of `v` at position `ι p`, which
  becomes live, changes no other element of the range and no element
  outside it, and returns normally. Afterwards `v` is unspecified.
  Destroying `v` then returns normally and changes no element.

What the signature implies:

- (H-less.3), "depends only on the values" for each call form separately,
  and "does not modify its arguments" in (H-less.2), are the semantic
  requirements of `indirect_strict_weak_order<I>`. It checks
  `strict_weak_order<Less&, iter_reference_t<I>, iter_reference_t<I>>`,
  which is the form `less(*i, *j)`, and
  `strict_weak_order<Less&, iter_value_t<I>&, iter_reference_t<I>>`, which
  is the form `less(v, *--j)`, since `v` is a non-`const` lvalue of type
  `iter_value_t<I>`.
- The values in (H-out), (H-shift) and (H-in) come from
  `indirectly_movable_storable<I, I>`:
  - its semantic requirement says that after
    `iter_value_t<I> obj(ranges::iter_move(i))`, `obj` equals the value
    previously denoted by `*i`;
  - `indirectly_movable<I, I>`, which it includes, requires
    `indirectly_writable<I, iter_rvalue_reference_t<I>>`, whose semantics
    say that after `*o = E`, `*o` equals the value of `E` before the
    assignment. This gives (H-shift);
  - it also requires `indirectly_writable<I, iter_value_t<I>>`, which gives
    (H-in) for the xvalue `std::move(v)`;
  - when the source is an xvalue, it is left valid but unspecified. "Dead"
    is the conservative reading: the proof never reads such a position.

The rest are additional assumptions, as in `insertion-proofs.md` §0.4:

- (H-ref) for proxy reference types;
- that the two call forms of `less` compute the same `lt` (H-less.1). The
  concept requires each form to be a strict weak order, but does not
  explicitly relate the forms. For `std::less<>`, `std::ranges::less`, or a
  comparator taking both parameters as `T const&`, both forms evaluate the
  same expression on the same values, so this is immediate;
- the frame parts of (H-less.2), (H-out), (H-shift) and (H-in);
- the normal returns. The comment of `insertion_sort_move` notes what
  happens otherwise: if `less` or a move throws while the element is in
  `v`, `[b, e)` is no longer a permutation of the input.

The code initializes `v` by copy-initialization, while the semantic
requirement is stated for direct-initialization. They can only differ for a
proxy `iter_rvalue_reference_t<I>` whose conversion to `iter_value_t<I>` is
`explicit`, in which case the code does not compile.

## 1. Instantiating the Rocq parameters

`A`, `leb`, Lemma P, the identity (K), `pad`, `â` and `a₀` are those of
`insertion-proofs.md` §1. (K) reads `lt(x[q+1], x[q]) = negb (leb (x[q]) (x[q+1]))`.
It is used below with a value of `v` in place of `x[q+1]`, which is the same
identity for another value of `A`.

## 2. Rocq small-step semantics

The machine, `Outer`, `Ins`, `Done`, the test `t(a, c')`, the rules R1 to
R5, Lemmas S1 and S2, the Corollary and Lemma M are those of
`insertion-proofs.md` §2. Recall:

| name | from | to | side condition |
|---|---|---|---|
| R1 | `Outer(a, i, S len')` | `Ins(a, i, S len', i)` | |
| R2 | `Ins(a, i, len, S c')` | `Ins(swap a (S c') c', i, len, c')` | `t(a, c') = true` |
| R3 | `Ins(a, i, S len', S c')` | `Outer(a, i+1, len')` | `t(a, c') = false` |
| R4 | `Ins(a, i, S len', 0)` | `Outer(a, i+1, len')` | |
| R5 | `Outer(a, i, 0)` | `Done(a)` | |

with `t(a, c') = negb (leb (a c') (a (S c')))`.

## 3. C++ small-step semantics

A C++ state is a program point together with `x`, the value of `v` when it
is initialized, and the indices `ι(i)`, `ι(j)`, `ι(hole)` of the live
iterators.

| point | about to execute |
|---|---|
| Q0 | test `b == e` (entry) |
| Q1 | `I i = std::next(b)` |
| Q2 | outer test `i != e` |
| Q3 | `I j = std::prev(i)` |
| Q4 | condition `less(*i, *j)` |
| Q5 | `std::iter_value_t<I> v = std::ranges::iter_move(i)` |
| Q6 | `I hole = i` |
| Q7 | `*hole = std::ranges::iter_move(j)` |
| Q8 | `hole = j` |
| Q9 | `hole != b`, the left operand of `&&` |
| Q10 | `less(v, *--j)`, the right operand of `&&` (decrement, then call) |
| Q11 | `*hole = std::move(v)`, then the destruction of `v`, `hole` and `j` at the end of the body |
| Q12 | `++i` |
| Q13 | return |

The control flow is:

- Q0 → Q13 if `b == e`, else Q0 → Q1; Q1 → Q2;
- Q2 → Q3 if `i != e`, else Q2 → Q13; Q3 → Q4;
- Q4 → Q5 if `less(*i, *j)`, else Q4 → Q12 (`continue`, which destroys `j`);
- Q5 → Q6 → Q7 → Q8 → Q9;
- Q9 → Q10 if `hole != b`, else Q9 → Q11 (`&&` does not evaluate `less`);
- Q10 → Q7 if `less(v, *--j)`, else Q10 → Q11;
- Q11 → Q12 → Q2.

Destroying iterators changes nothing (H-iter). Destroying `v` is covered by
(H-in).

> **Lemma C (C++ invariant).** If `N > 0`, then in every reachable state:
> - Q1: `N ≥ 1`.
> - Q2: `1 ≤ p ≤ N`.
> - Q3, Q4, Q5, Q12: `1 ≤ p < N`. Q4, Q5: `ι(j) = p - 1`. Q5:
>   `lt(x[p], x[p-1])`.
> - Q6: `ι(j) = p - 1`, `v` holds the value `u` that was `x[p]` at Q5, and
>   `lt(u, x[p-1])`.
> - Q7: `1 ≤ c ≤ p`, `ι(j) = c - 1`, and `lt(v, x[c-1])`.
> - Q8: `1 ≤ c ≤ p` and `ι(j) = c - 1`.
> - Q9, Q11: `0 ≤ c < p`. Q9: `ι(j) = c`.
> - Q10: `1 ≤ c < p` and `ι(j) = c`.
> - **Dead positions:** none at Q0 to Q5 and at Q12, Q13; exactly `p` at Q6;
>   exactly `c` at Q7, Q9, Q10 and Q11; exactly `ι(j)` at Q8.
>
> In particular `std::prev(i)` at Q3 and `--j` at Q10 are applied to
> iterators with index `≥ 1`, every dereference is in range, `less` is only
> given live positions, the move at Q7 is between the distinct positions
> `c - 1` and `c` with a live source, and the element of an insertion whose
> first test is false is not moved.

*Proof.* Induction on the length of the execution. The index facts come
from (H-iter). `less` is not given `i`, `j` or `hole` (only the values they
denote), so it cannot change an index.

- Q0 → Q1, Q1 → Q2, Q2 → Q3, Q12 → Q2: as Lemma C of `insertion-proofs.md`
  (P0, P1, P2, P9).
- Q3 → Q4: `p ≥ 1`, so `std::prev(i)` is valid and `ι(j) = p - 1`.
- Q4 → Q5: by (H-ref) and (H-less.1) the condition is `lt(x[p], x[p-1])`,
  and by (H-less.2) `x` is unchanged.
- Q4 → Q12: nothing has been moved.
- Q5 → Q6: by (H-out), `v` holds `u = x[p]` and `p` becomes dead. No other
  position changes, so `x[p-1]` and `lt(u, x[p-1])` are kept.
- Q6 → Q7: `c = ι(hole) = p`, so `ι(j) = c - 1` and `lt(v, x[c-1])`, and
  the dead position `p` is `c`.
- Q7 → Q8: `c` is dead and `c - 1` is live and different, so (H-shift)
  applies. Afterwards `c` is live and `c - 1 = ι(j)` is the only dead
  position. The iterators are unchanged.
- Q8 → Q9: `ι'(hole) = ι(j) = c - 1`, so `0 ≤ c' < p`, `ι(j) = c'`, and the
  dead position is `c'`.
- Q9 → Q10: the test gives `c ≥ 1`.
- Q10 → Q7: `--j` gives `ι(j) = c - 1 ≥ 0`. The condition was true, so by
  (H-ref) and (H-less.1) `lt(v, x[c-1])`, and `x` is unchanged (H-less.2).
  `c ≤ p` because `c < p` at Q10.
- Q10 → Q11, Q9 → Q11: `c` is unchanged.
- Q11 → Q12: by (H-in), position `c` becomes live, so no position is dead.
  ∎

## 4. Abstraction function and step correspondence

### 4.1 The abstraction function α

| point | α(state) |
|---|---|
| Q0, Q1 | `Outer(â(x), 1, N - 1)` |
| Q2, Q3 | `Outer(â(x), p, N - p)` |
| Q4, Q5 | `Ins(â(x), p, N - p, p)` |
| Q6 | `Ins(â(x[p ↦ v]), p, N - p, p)` |
| Q7, Q9, Q10 | `Ins(â(x[c ↦ v]), p, N - p, c)` |
| Q8 | `Ins(â(x[ι j ↦ v]), p, N - p, ι j)` |
| Q11 | `Outer(â(x[c ↦ v]), p + 1, N - p - 1)` |
| Q12 | `Outer(â(x), p + 1, N - p - 1)` |
| Q13 | `Done(â(x))` |

By Lemma C, the position replaced by `v` is exactly the dead position at
Q6 to Q11, so α reads only live values. The abstract array is the range
with the element being inserted put back into the hole. This is where the
swap version keeps it: in `insertion_sort_swap`, that element is at
position `c` of the range.

As at P8 of `insertion-proofs.md`, Q8 is one statement behind the machine:
the shift has run, but `hole = j` has not. α shows the new position
`ι(j) = c - 1`. Likewise, Q11 and Q12 show `p + 1`, because the insertion is
over.

### 4.2 Step table

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | Q0 → Q1: `b == e` is false | stutter | test only; gives `N > 0` |
| 2 | Q0 → Q13: `b == e` is true | **R5** | as row 2 of `insertion-proofs.md` |
| 3 | Q1 → Q2: `I i = std::next(b)` | stutter | `p = 1` |
| 4 | Q2 → Q3: `i != e` is true | stutter | test only; gives `p < N` |
| 5 | Q2 → Q13: `i != e` is false | **R5** | as row 5 of `insertion-proofs.md` |
| 6 | Q3 → Q4: `I j = std::prev(i)` | **R1** | see below |
| 7 | Q4 → Q5: `less(*i, *j)` is true | stutter | `x' = x` (H-less.2) |
| 8 | Q4 → Q12: `less(*i, *j)` is false | **R3** | see below |
| 9 | Q5 → Q6: `v = iter_move(i)` | stutter | see below |
| 10 | Q6 → Q7: `I hole = i` | stutter | `c = p`, so `α(Q7) = Ins(â(x[p ↦ v]), …, p) = α(Q6)` |
| 11 | Q7 → Q8: `*hole = iter_move(j)` | **R2** | see below |
| 12 | Q8 → Q9: `hole = j` | stutter | `c' = ι j`, so `α(Q9) = α(Q8)` |
| 13 | Q9 → Q10: `hole != b` is true | stutter | test only; gives `c ≥ 1` |
| 14 | Q9 → Q11: `hole != b` is false | **R4** | see below |
| 15 | Q10 → Q7: `less(v, *--j)` is true | stutter | `c` unchanged and `x' = x` (H-less.2); only `ι j` changes, and α at Q7 does not mention it |
| 16 | Q10 → Q11: `less(v, *--j)` is false | **R3** | see below |
| 17 | Q11 → Q12: `*hole = std::move(v)` | stutter | see below |
| 18 | Q12 → Q2: `++i` | stutter | `p' = p + 1` |

In rows 1, 3, 4, 10, 12, 13 and 18, `x' = x` and the value of `v` is
unchanged, by (H-iter). In rows 7 and 15, `less` changes nothing (H-less.2).

**Row 6 (R1).** `α(Q3) = Outer(â, p, N - p)` with `p < N` (Lemma C), so
`N - p = S len'`. R1 gives `Ins(â, p, N - p, p)`, which is `α(Q4)`, because
only `j` changes.

**Row 8 (R3).** `α(Q4) = Ins(â(x), p, S len', S (p-1))`, since `p ≥ 1`. The
R3 side condition is `t(â(x), p - 1) = false`. Since `p - 1, p < N`, by
(K) `t(â(x), p - 1) = lt(x[p], x[p-1])`, which is the C++ condition by
(H-ref) and (H-less.1). It is false. R3 gives `Outer(â(x), p + 1, len')`,
which is `α(Q12)`, because `x' = x`. Nothing has been moved.

**Row 9 (save).** After the step, `v` holds `x[p]` and `p` is dead (H-out),
with every other position unchanged. So `x'[p ↦ v] = x` at every position,
and `α(Q6) = Ins(â(x), p, N - p, p) = α(Q5)`.

**Row 11 (R2).** Let `z := x[c ↦ v]`, the abstract contents before the
step. By Lemma C at Q7, `1 ≤ c ≤ p < N`, `ι j = c - 1`, and
`lt(v, x[c-1])`. Since `z[c] = v` and `z[c-1] = x[c-1]`, (K) gives
`t(â(z), c - 1) = lt(z[c], z[c-1]) = true`, so R2 applies to
`α(Q7) = Ins(â(z), p, N - p, S (c-1))` and gives
`Ins(swap (â(z)) c (c-1), p, N - p, c - 1)`. After the step, by (H-shift),
`x'[c] = x[c-1]`, position `c - 1` is dead, and `x'[k] = x[k]` elsewhere,
so `α(Q8) = Ins(â(x'[c-1 ↦ v]), p, N - p, c - 1)`. It remains to show
`x'[c-1 ↦ v] = swap z c (c-1)` on `0..N` (beyond `N`, both are `pad`):

- at `c`: `x'[c] = x[c-1] = z[c-1]`, and `swap` gives `z (c-1)`;
- at `c - 1`: the value of `v`, and `swap` gives `z c`, which is `v`;
- elsewhere: `x'[k] = x[k] = z[k]`, and `swap` gives `z k`.

So one shift is one swap of `insert_before`: the element shifted right is
the one that the swap moves right, and the element moved left by the swap
is `v`, which α already shows in the new hole.

**Row 14 (R4).** The test is false, so `c = 0` (H-iter), and
`α(Q9) = Ins(â(x[0 ↦ v]), p, N - p, 0)`, with `N - p = S len'`. R4 gives
`Outer(â(x[0 ↦ v]), p + 1, len')`, which is `α(Q11)`, because nothing
changes.

**Row 16 (R3).** At Q10, `1 ≤ c < p` and `ι j = c` (Lemma C). The step
decrements `j` to `c - 1`, then calls `less(v, *j)`. By (H-ref) and
(H-less.1), the result is `lt(v, x[c-1])`. With `z := x[c ↦ v]`, this is
`t(â(z), c - 1)` by (K), as in row 11. It is false, so R3 applies to
`α(Q10) = Ins(â(z), p, S len', S (c-1))` and gives
`Outer(â(z), p + 1, len')`. `x` is unchanged (H-less.2), so this is
`α(Q11)`.

**Row 17 (load).** By (H-in), `x' = x[c ↦ v]`, with `c` live again, so
`α(Q12) = Outer(â(x'), p + 1, N - p - 1) = α(Q11)`. Destroying `v`,
`hole` and `j` changes nothing.

> **Lemma R (refinement).** If `σ → σ'` is a C++ step between reachable
> states, then either `α(σ') = α(σ)`, or `α(σ) → α(σ')` is exactly one of
> R1 to R5.

*Proof.* The rows cover every step allowed by the control flow of §3, and
each was checked above. Lemma C is stated for `N > 0`. The only step
reachable when `N = 0` is row 2, which does not use it. ∎

## 5. Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-ref), (H-less), (H-out),
> (H-shift) and (H-in), and that `pad` exists (`insertion-proofs.md` §1.2).
> Then `insertion_sort_move(b, e, less)` terminates, and
> `x_f[k] = sort a₀ N k` for every `k < N`. Its `less` calls are, in order
> and with the same results, the comparisons of the R2 and R3 steps of the
> run of §2: each is made on the values `a (S c')` and `a c'` of the test
> `t(a, c')`. Consequently:
> 1. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 2. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 3. **frame:** no element outside `[b, e)` is modified, and on return every
>    position of `[b, e)` is live.

*Proof.* As in `insertion-proofs.md` §5, with these changes.

- *Simulation.* By Lemma R, the merged sequence of α images is a run of
  the machine from `Outer(a₀, 1, N - 1)`, hence a prefix of the unique run
  that ends in `Done(sort a₀ N)`.
- *Comparisons.* The steps that call `less` are rows 7, 8, 15 and 16. Rows
  8 and 16 are R3 steps. Rows 7 and 15 are each followed by row 11, an R2
  step, after only stutters (rows 9 and 10 for row 7). Each call returns
  the value of the test `t` of that R2 or R3 step (rows 8, 11 and 16). The
  R2 steps reached through row 7 and row 15 are distinct, and every R2 step
  is row 11, which is reached from Q6 or from Q10, that is after row 7 or
  row 15. So the calls correspond one to one, in order, to the R2 and R3
  steps.
- *Termination.* The stutter steps form no cycle, and there are at most 3
  consecutive ones: the chains are Q0 → Q1 → Q2 → Q3,
  Q4 → Q5 → Q6 → Q7 (rows 7, 9, 10), Q8 → Q9 → Q10 → Q7 (rows 12, 13, 15)
  and Q11 → Q12 → Q2 → Q3 (rows 17, 18, 4). Every state other than Q13 has an enabled step that
  completes, by Lemma C and the normal returns of (H-less.4), (H-out),
  (H-shift) and (H-in). So the execution is finite and ends at Q13, the
  only point whose image is a `Done` configuration. At Q13 no position is
  dead (Lemma C), so `â(x_f)` is defined from live values, and
  `â(x_f) = sort a₀ N`.
- *Correctness.* Lemma P and `sort_is_correct` from `InsertionProofs.v`, as
  in `insertion-proofs.md` §5. The frame comes from (H-iter), (H-ref),
  (H-less.2), (H-out), (H-shift) and (H-in). ∎

So `insertion_sort_move` and `insertion_sort_swap` are two refinements of
the same machine run. Their `less` calls are the same, on the same values,
with the same results. The first argument of a call is at position `c`
in `insertion_sort_swap` and is `v` in `insertion_sort_move`, except for the
first comparison of each insertion, which is `less(*i, *j)` in both.

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemma C (valid dereferences); termination |
| (H-iter) | the index arithmetic and tests of Lemma C; rows 3, 10, 12, 13, 14, 18 |
| (H-ref) | rows 8 and 16, and the Q5 and Q7 facts of Lemma C: `less` sees the values at `p`, `p - 1` and `c - 1` |
| (H-less.1), both call forms | rows 8 and 16 and the R2 side condition of row 11, through (K) |
| (H-less.2) | rows 7, 8, 15, 16: `x' = x`; the frame |
| (H-less.3) | Lemma P: the `TotalPreorder` instance needed to state `sort`, and `sort_is_correct` |
| (H-less.4) | termination |
| (H-out) | row 9; the dead position at Q6 |
| (H-shift) | row 11; the dead position at Q8 |
| (H-in) | row 17; no position dead on return |

As for `insertion_sort_swap`, the step correspondence holds for any
deterministic `less` without side effects on the elements, provided its two
call forms agree, and the strict weak order is needed to identify the
machine with `sort` and to turn "implements `sort`" into "sorts".

### 6.2 Details of the code that carry the correspondence

- **The first test is made before the save.** `less(*i, *j)` compares the
  element with its left neighbour in place. If it is false, which is R3 at
  `c = p`, the insertion ends without any move: "an element already in
  place is not moved". If the save came first, the result would be the same,
  but two moves would be wasted.
- **The hole is the position `c` of the model.** α fills it with `v`, and
  Lemma C shows that it is the only dead position. A shift writes the hole
  and creates a new hole one position to the left, which is the swap of R2
  as seen through α.
- **`hole != b` is tested before `less`**, and `&&` skips the comparison
  when it is false. This is the `O` branch of `insert_before` (R4), which
  makes no comparison either. Since `j` is decremented inside the right
  operand, it is only decremented when `hole != b`, so it never goes
  before `b`.
- **The test is strict**, as in `insertion_sort_swap`: `less(v, *--j)`
  shifts only elements strictly greater than `v`. By (K), that is the
  negation of `a c' ≼? a (S c')`. A non-strict test would shift equivalent
  elements, and the result would not be `sort`.
- **`do … while`.** The body runs once before the first test of the loop,
  because the first comparison was made by `less(*i, *j)` before the save.
  Rows 7, 9, 10 and 11 are the first R2 step of the insertion.

### 6.3 Counts

Every R2 or R3 step is one `less` call, as in `insertion-proofs.md` §6.2, so
`insertion_sort_move` makes exactly the comparisons of
`insertion_sort_swap`. Every R2 step is one shift (row 11). An insertion
whose first test is true makes one save and one load. With `I` the number
of inversions of `x₀` and `K` the number of insertions whose first test is
true:

- `#R2 = I`, because each swap of `insert_before` removes exactly one
  inversion and `sort` removes them all;
- an insertion's first test is true exactly when `x₀[p]` has a strictly
  greater element at its left. Before insertion `p`, the prefix `0..p`
  holds the elements of `x₀[0..p]`, sorted, so its last element is their
  maximum.

So `#move = I + 2K`, which is the formula in the comment above the function.

For example, on `data/numbers_10.txt` (`27 76 31 44 55 64 91 3 76 30`),
`insertion_sort_move_indirect` with counting operations, as in
`tools/sort_lab`, makes 27 comparisons, like `insertion_sort_swap`, and 33
moves: `I = 19` shifts (the 19 swaps of `insertion_sort_swap`) and
`K = 7` saves and loads. A literal Python transcription of `insert_before`
and `sort_impl`, recording the position pair `(S c', c')` and the result of
each test, gives the comparison trace of `insertion_sort_move_indirect`,
with the first position replaced by the temporary after the first
comparison of each insertion. They were compared on random inputs of every
length from 0 to 69 (with and without duplicates), on sorted, reversed and
constant inputs, and on `data/numbers_10.txt`, `numbers_100.txt` and
`numbers_1000.txt`. The final contents and `#move = I + 2K` were checked on
the same inputs, as well as the fact that no move has equal source and
target.

### 6.4 `insertion_sort_move_indirect`

```cpp
template<std::bidirectional_iterator I, std::sentinel_for<I> S,
         typename IndirectLess, typename IndirectMove,
         typename IndirectSave, typename IndirectLoad>
  requires std::indirectly_movable_storable<I, I> &&
           std::invocable<IndirectLess&, I, I> && std::invocable<IndirectMove&, I, I> &&
           std::invocable<IndirectSave&, I> && std::invocable<IndirectLoad&, I, std::iter_value_t<I>&> &&
           std::invocable<IndirectLess&, std::iter_value_t<I>&, I> &&
           std::convertible_to<std::invoke_result_t<IndirectSave&, I>, std::iter_value_t<I>>
void insertion_sort_move_indirect(
    I b, S e, IndirectLess less, IndirectMove move, IndirectSave save, IndirectLoad load) {
  if (b == e) return;
  for (I i = std::next(b); i != e; ++i) {
    I j = std::prev(i);
    if (! less(i, j)) continue;
    std::iter_value_t<I> v = save(i);
    I hole = i;
    do {
      move(hole, j);
      hole = j;
    } while (hole != b && less(v, --j));
    load(hole, v);
  }
}
```

It has the control flow of `insertion_sort_move`, point by point:
`less(*i, *j)` becomes `less(i, j)`, `iter_move(i)` becomes `save(i)`,
`*hole = iter_move(j)` becomes `move(hole, j)`, `less(v, *--j)` becomes
`less(v, --j)`, and `*hole = std::move(v)` becomes `load(hole, v)`. So
§2 to §5 apply unchanged once the hypotheses about these operations are
replaced:

- (H-less) comes from the precondition "`less(p, q) == r(*p, *q)` and
  `less(v, q) == r(v, *q)` for a strict weak order `r`", with `lt := r`.
  Unlike the value version, the agreement of the two call forms is stated
  by the precondition;
- (H-shift) comes from "`move(p, q)` moves `*q` into `*p`". The
  precondition adds that it is never called with `p == q`. That is a
  guarantee of the function, and Lemma C proves it: the positions are
  `c` and `c - 1`;
- (H-out) and (H-in) come from "`save(p)` moves `*p` out and returns it;
  `load(p, v)` moves `v` into `*p`". `v` is copy-initialized from the
  result of `save`, which the `convertible_to` constraint allows. With a
  `save` that returns `iter_value_t<I>`, as the one of `tools/sort_lab`
  does, the initialization is a guaranteed copy elision.

As in `insertion-proofs.md` §6.3, the frames (the operations are given
iterator copies, and may write through them), the normal returns, and
copying and destroying the four function objects without touching an
element are additional assumptions. The constraints check calls on lvalue
function objects, as the code makes them, but with rvalue `I` arguments,
while the code passes lvalues (`i`, `j`, `hole`, and `--j` in
`less(v, --j)`); they can only differ for a callable overloaded on the
value category of its arguments.

The comment of `insertion_sort_move_indirect` claims "the same comparisons
and moves as `insertion_sort_move`, in the same order". Both are matched to
the same machine run by the same α, step for step, so this holds whenever
both sets of hypotheses hold.
