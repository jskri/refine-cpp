Note: LLM-generated file

# Refinement proof: `selection_sort` implements `sort`

This document argues informally that `selection_sort` in
`include/refine/selection_sort.hpp` implements `sort` from
`models/sorts/Selection.v`. The argument is a step-by-step refinement.
Section 2 turns `sort` into a small-step machine. Section 4 gives an
abstraction function from C++ states to machine configurations, and checks
that every C++ step is either a nonempty finite sequence of machine steps or
a stuttering step, which leaves the abstract configuration unchanged. The
call to `std::ranges::min_element` is a single C++ step: the standard
specifies its result but not the comparisons it makes, so it is matched as a
whole with the machine's search for the minimum (Lemma F). Section 5
combines this with `sort_is_correct` from `models/sorts/SelectionProofs.v`,
so the C++ function inherits sortedness, permutation and frame.

`selection_sort_indirect` is discussed in §6.3.

## 0. The two programs and conventions

### 0.1 C++ (`selection_sort` in `include/refine/selection_sort.hpp`)

```cpp
// precondition: bounded_range(b, e)
template<std::forward_iterator I,
         std::sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void selection_sort(I b, S e, Less less = {}) {
  for (; b != e; ++b) {
    std::ranges::iter_swap(std::ranges::min_element(b, e, less), b);
  }
}
```

The function advances `b` itself, so `b₀` denotes the value of `b` on entry.
`e` may be a sentinel: the function only evaluates `b != e`, and (H-iter)
below states what that comparison means. The default `less` only supplies an
argument, and the range overload forwards to this function, so they follow
from it.

### 0.2 Rocq (`models/sorts/Common.v`, `models/sorts/Selection.v`)

`swap` is defined in `Common.v`:

```coq
Definition swap {A : Type} (a : ℕ → A) (i i' : ℕ) : ℕ → A :=
  λ k, if k =? i  then a i' else
       if k =? i' then a i  else
       a k.
```

The sort is defined in `Selection.v`, inside `Section Spec` with
`Context {A : Type} `{TotalPreorder A}`:

```coq
Fixpoint find_min_index (a : ℕ → A) (min i len : ℕ) : ℕ :=
  match len with
  | O => min
  | S len' =>
    let min' := if a min ≼? a i then min else i in
    find_min_index a min' (i+1) len'
  end.

Fixpoint sort_impl (a : ℕ → A) (i len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
    let j := find_min_index a i (i+1) len' in
    let a' := swap a i j in
    sort_impl a' (i+1) len'
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  sort_impl a 0 len.
```

`a min ≼? a i` is notation for `leb (a min) (a i)`. `SelectionProofs.v`
works in `Section Proofs` with `Context {A : Type} `{TotalPreorder A}` and
proves `sort_is_correct : sort_correct (A:=A) sort`, using the lemmas
`find_min_step`, `find_min_range`, `find_min_le_start` and
`find_min_le_window` about `find_min_index`. It also proves
`find_min_moved` and `find_min_first`, used in §4.2.

### 0.3 Notation

- `N` is `distance(b₀, e)`.
- For an iterator `it` into `[b₀, e]`, `ι(it)` is `distance(b₀, it)`, its
  index.
- `x` is the current contents of the range: `x[k]` is the value `*(b₀+k)`
  for `k < N`. `x₀` is the contents on entry and `x_f` the contents on
  return.
- `swap a p q` is the Rocq `Common.swap`. It is the `a'` of `sort_impl` with
  `p := i` and `q := j`.
- `a..b` is the half-open interval `[a, b)` of naturals.

### 0.4 Hypotheses

- **(H-range)** `[b₀, e)` is a bounded range: `e` is reachable from `b₀` by
  `N` increments, and every `it` with `0 ≤ ι(it) < N` is dereferenceable.
- **(H-iter)** `I` models `forward_iterator` and `S` models
  `sentinel_for<I>`. Because of the multipass guarantee, for iterators in
  `[b₀, e]`: `ι(++it) = ι(it)+1`, `it₁ == it₂ ⇔ ι(it₁) = ι(it₂)`,
  `it == e ⇔ ι(it) = N`, and copying, comparing and incrementing iterators
  leaves `x` unchanged.
- **(H-less)** For `p, q` in `[b₀, e)`, the call `less(*p, *q)`
  1. depends only on the values `x[ι p]` and `x[ι q]`. Write `lt(u, v)` for
     the resulting mathematical function `A → A → bool`.
  2. does not modify any element, in or outside the range. Effects on state
     that is not an element of the underlying sequence are allowed.
  3. `lt` is a strict weak order: irreflexive, transitive, and incomparability
     (`¬lt(u,v) ∧ ¬lt(v,u)`) is transitive.
  4. returns normally: every call terminates and does not throw.
- **(H-min)** For `p` in `[b₀, e)`, the call
  `std::ranges::min_element(p, e, less)`
  1. returns the first iterator `m` in `[p, e)` such that `less(*j, *m)` is
     false for every `j` in `[p, e)`;
  2. calls `less` exactly `N - ι(p) - 1` times, and otherwise only uses
     iterator operations, so by (H-iter) and (H-less.2) it leaves `x`
     unchanged and modifies no element outside the range;
  3. returns normally.
- **(H-swap)** For `p, q` in `[b₀, e)`, `std::ranges::iter_swap(p, q)`
  changes `x` to `x'` where `x'[ι p] = x[ι q]`, `x'[ι q] = x[ι p]`,
  `x'[k] = x[k]` for every other `k`, and no element outside the range is
  modified. When `p == q` this says `x' = x`. Every call returns normally: it
  terminates and does not throw.

Here is where each one comes from.

- (H-range) is the `bounded_range` precondition, and (H-iter) is the
  semantics of `forward_iterator` and `sentinel_for`.
- (H-less.1), (H-less.3), and "does not modify its arguments" in (H-less.2)
  are the semantic requirements of `indirect_strict_weak_order<I>`, through
  `strict_weak_order` and `regular_invocable` (equality preservation).
- (H-min.1) and the comparison count in (H-min.2) are the specification of
  `ranges::min_element` ([alg.min.max]). `min_element` takes `less` by
  value, so each call works on a copy; by equality preservation the copy
  computes the same `lt`.
- In (H-swap), the exchange is the specification of `ranges::iter_swap`
  ([iterator.cust.swap]), which `permutable` makes available through
  `indirectly_swappable`. It calls an `iter_swap` found by ADL, which must
  exchange the values, or `ranges::swap(*p, *q)`, or exchanges the values
  through `iter_move`. For `p == q`, exchanging a value with itself leaves it
  unchanged.

The rest are additional assumptions:

- The frame part of (H-less.2): `regular_invocable` only restricts the
  arguments and the function object, so a `less` that writes through a
  captured pointer satisfies the concept.
- In (H-min.2), that `min_element` does nothing else than iterator
  operations and calls to `less`. The standard specifies its result and its
  number of comparisons, not its implementation.
- The frame part of (H-swap): an ADL `iter_swap` or `swap` must exchange the
  two values, but nothing stops it from modifying other elements.
- (H-less.4), (H-min.3) and the last sentence of (H-swap): the conclusions
  above describe the effect of a call that returns, and §5 needs every C++
  step to complete.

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
lt(x[j], x[m]) = negb (leb (x[m]) (x[j]))                          (K)
```

It holds by definition of `leb`, for any boolean `lt`. With it, the
condition of (H-min.1), `¬lt(x[j], x[m])` for every `j`, says that `x[m]`
is a minimum for `≼`. Lemma F, which relates this to `find_min_index`,
needs the preorder laws, so Lemma P is needed there. It is also needed for the
refinement itself: `find_min_index`, `sort_impl` and `sort` take a `TotalPreorder A`
instance, so Lemma S2, which links the machine of §2 to `sort_impl`, only
makes sense once Lemma P supplies that instance. §5 uses Lemma P again, to
apply `sort_is_correct`.

### 1.2 The initial Rocq array

`a : ℕ → A` is total, while the C++ range has `N` elements. If `N = 0`, the
C++ function evaluates `b != e`, which is false, and it returns. Nothing is
read or written. Every conclusion of §5 is vacuous because `0..0` is empty.
**From here on assume `N > 0`**, and fix the padding value `pad := x₀[0]`.

For contents `x`, the abstract array is

```
â(x) := λ k, if k <? N then x[k] else pad
```

and `a₀ := â(x₀)`.

## 2. Rocq small-step semantics

`sort` is a function, so to say "one Rocq step" we unfold its evaluation
into a transition system. Each transition is one unfolding (δ/ι-reduction)
of `find_min_index` or `sort_impl`.

**Configurations.**

- `Outer(a, i, len)` means that `sort_impl a i len` is being evaluated.
- `Inner(a, i, len, m, k, n)` means that `find_min_index a m k n` is being
  evaluated as the `let j := …` of `sort_impl a i len`.
- `Done(a)` means that the result is `a`.

**Transitions.**

| name | from | to |
|---|---|---|
| R1 | `Outer(a, i, S len')` | `Inner(a, i, S len', i, i+1, len')` |
| R2 | `Inner(a, i, len, m, k, S n')` | `Inner(a, i, len, if leb (a m) (a k) then m else k, k+1, n')` |
| R3 | `Inner(a, i, S len', m, k, 0)` | `Outer(swap a i m, i+1, len')` |
| R4 | `Outer(a, i, 0)` | `Done(a)` |

R1 is the `S len'` branch of `sort_impl` up to the `let j`. R2 is the `S len'`
branch of `find_min_index`. R3 is its `O` branch (`j := m`) followed by the
`let a'` and the tail call. R4 is the `O` branch of `sort_impl`. The left-hand
sides do not overlap, so the machine is deterministic.

> **Lemma S1.** `Inner(a, i, S len', m, k, n) →* Inner(a, i, S len', find_min_index a m k n, k+n, 0)`
> by `n` R2 steps.

*Proof.* Induction on `n`, generalizing `m` and `k`. For `n = 0`, use
`find_min_index a m k 0 = m` and zero steps. For `n = S n'`, one R2 step
gives `Inner(…, m', k+1, n')` with `m' = if leb (a m) (a k) then m else k`.
The induction hypothesis then reaches
`Inner(…, find_min_index a m' (k+1) n', k+1+n', 0)`. By the `S` branch of the
Fixpoint, `find_min_index a m' (k+1) n' = find_min_index a m k (S n')`, and
`k+1+n' = k+n`. ∎

> **Lemma S2 (adequacy).** `Outer(a, i, len) →* Done(sort_impl a i len)`.

*Proof.* Induction on `len`, generalizing `a` and `i`. For `len = 0`, one R4
step reaches `Done(a)`, and `sort_impl a i 0 = a`. For `len = S len'`:

- R1 goes to `Inner(a, i, S len', i, i+1, len')`.
- Lemma S1 goes to `Inner(a, i, S len', j, i+1+len', 0)` with
  `j = find_min_index a i (i+1) len'`.
- R3 goes to `Outer(swap a i j, i+1, len')`.
- The induction hypothesis reaches `Done(sort_impl (swap a i j) (i+1) len')`.
  By the `S` branch of `sort_impl` this is `Done(sort_impl a i (S len'))`. ∎

**Corollary.** `Outer(a₀, 0, N) →* Done(sort a₀ N)`. Since the machine is
deterministic, this is the only maximal run from `Outer(a₀, 0, N)`.

> **Lemma M (machine invariant).** Every configuration reachable from
> `Outer(a₀, 0, N)` satisfies:
> - `Outer(a, i, len)`: `i + len = N`;
> - `Inner(a, i, len, m, k, n)`: `i + len = N`, `len ≥ 1`, `k + n = N`, and
>   `i ≤ m < k`;
> - in every configuration, `a k = pad` for all `k ≥ N`.

*Proof.* Initially `0 + N = N`, and `a₀ k = pad` for `k ≥ N` by definition
of `â`.

- R1: `m = i < i+1 = k`, and `k + n = i+1+len' = i+len = N`.
- R2: `m' ∈ {m, k}`, so `i ≤ m' < k+1`, and `(k+1) + n' = k + n`.
- R3: `n = 0` gives `k = N`, so `i ≤ m < N`. `swap a i m` changes only
  positions `i` and `m`, which are both `< N`, so the padding is kept. Also
  `(i+1) + len' = i + len = N`.
- R4: nothing changes. ∎

So the machine only reads (in R2) and writes (in R3) positions `< N`.

## 3. C++ small-step semantics

A C++ state is a program point together with `x`, `ι(b)`, and at P3 the
index `ι(m)` of the result of `min_element`. The program points are the
following.

| point | about to execute |
|---|---|
| P1 | loop test `b != e` (entry, with `ι(b) = 0`) |
| P2 | `std::ranges::min_element(b, e, less)`, whose result is named `m` |
| P3 | `std::ranges::iter_swap(m, b)` |
| P4 | `++b` |
| P5 | return |

A step is the execution of the expression at one program point. In
particular the whole call to `min_element` is a single step.

> **Lemma C (C++ invariant).** In every reachable state:
> - P1: `0 ≤ ι(b) ≤ N`.
> - P2, P4: `ι(b) < N`.
> - P3: `ι(b) ≤ ι(m) < N`.
>
> In particular every iterator passed to `min_element` (at P2) or
> `iter_swap` (at P3) is in `[b₀, e)`, as (H-min) and (H-swap) require.

*Proof.* Induction on the length of the execution. The index facts come
from (H-iter).

- Entry: `ι(b) = 0 ≤ N`.
- P1 → P2: the test `b != e` is true, so `ι(b) ≠ N`, and with `ι(b) ≤ N`
  this gives `ι(b) < N`.
- P2 → P3: `[b, e)` is not empty, and by (H-min.1) `m` is in it.
- P3 → P4: `iter_swap` changes no iterator.
- P4 → P1: `ι(b) < N`, so `++b` gives `ι'(b) = ι(b) + 1 ≤ N`. ∎

## 4. Abstraction function and step correspondence

### 4.1 The abstraction function α

Write `â` for `â(x)` with the current contents `x`.

| point | α(state) |
|---|---|
| P1, P2 | `Outer(â, ι b, N - ι b)` |
| P3 | `Inner(â, ι b, N - ι b, ι m, N, 0)` |
| P4 | `Outer(â, ι b + 1, N - ι b - 1)` |
| P5 | `Done(â)` |

As in a step-by-step refinement, a C++ step which *decides* something is
where the matching Rocq steps happen, and the bookkeeping steps that follow
it stutter. At P4 the swap has been done, so α shows the post-R3 index
`ι b + 1` even though `++b` has not yet run.

### 4.2 `min_element` computes `find_min_index`

The standard does not say which comparisons `min_element` makes, so it
cannot be matched with the R2 steps one by one. Instead, its result is
matched with the result of `find_min_index`. `find_min_index` keeps the
earlier index on ties, so it returns the *first* minimum:

> **Lemma F.** Let `a : ℕ → A`, `m < s`, `n`, and
> `r := find_min_index a m s n`.
> - (F1) If `r ≠ m`, then `¬(a m ≼ a r)`.
> - (F2) For every `k` in `{m} ∪ s..s+n` with `k < r`, `¬(a k ≼ a r)`.
>
> F1 is `find_min_moved` and F2 is `find_min_first` in `SelectionProofs.v`.
> The proofs below follow the Rocq ones.

*Proof of F1.* Induction on `n`, generalizing `m` and `s` (F1 does not need
`m < s`). For `n = 0`, `r = m`. For `n = S n'`, let `m'` be as in
`find_min_step`, so that `r = find_min_index a m' (s+1) n'`.

- If `a m ≼ a s`, then `m' = m`, and the induction hypothesis gives
  `¬(a m ≼ a r)`.
- Otherwise `m' = s` and `¬(a m ≼ a s)`. By `find_min_le_start`,
  `a r ≼ a s`. If `a m ≼ a r`, then `leb_trans` gives `a m ≼ a s`, a
  contradiction. ∎

*Proof of F2.* Induction on `n`, generalizing `m` and `s`. For `n = 0`,
`r = m`, and no index of `{m}` is `< m`. For `n = S n'`, with `m'` as
above, `m' < s+1`, so the induction hypothesis covers every `k` in
`{m'} ∪ (s+1)..(s+1+n')`. The only index left is the one of `m` and `s`
that `m'` discards.

- If `a m ≼ a s`, then `m' = m` and the index left is `s`. Assume `s < r`.
  Then `r ≠ m`, because `m < s`, and F1 for `find_min_index a m (s+1) n'`
  gives `¬(a m ≼ a r)`. If `a s ≼ a r`, then `a m ≼ a s` and `leb_trans`
  give `a m ≼ a r`, a contradiction.
- Otherwise `m' = s`, `¬(a m ≼ a s)`, and the index left is `m`. By
  `find_min_le_start`, `a r ≼ a s`. If `a m ≼ a r`, then `leb_trans` gives
  `a m ≼ a s`, a contradiction. ∎

> **Corollary G.** Let `p < N`, `it` be the iterator with `ι(it) = p`, and
> `r := find_min_index â p (p+1) (N-p-1)`. Then `p ≤ r < N`, and
> `min_element(it, e, less)` returns the iterator of index `r`.

*Proof.* `p ≤ r < N` is `find_min_range`. Let `l` be in `p..N`. Then
`â r ≼ â l`, by `find_min_le_start` if `l = p` and by `find_min_le_window`
otherwise. Since every index involved is `< N`, `â = x` on them, and by (K)
this is `¬lt(x[l], x[r])`. So the iterator of index `r` satisfies the
condition of (H-min.1). Let `k` be in `p..r`. By F2 with `m := p` and
`s := p+1`, `¬(â k ≼ â r)`, which by (K) is `lt(x[r], x[k])`. So `j := r`
shows that the iterator of index `k` does not satisfy the condition. Hence
the iterator of index `r` is the first one that does, and it is the result
of `min_element` by (H-min.1). By (H-iter), iterators with the same index
are equal. ∎

### 4.3 Step table

`x'` and `ι'` are the values after the step. A step not marked with machine
transitions is a stutter: we check `α(post) = α(pre)`. Otherwise we check
`α(pre) →⁺ α(post)` with the transitions given.

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | P1 → P2: `b != e` is true | stutter | test only; gives `ι b < N` |
| 2 | P2 → P3: `m = min_element(b, e, less)` | **R1, then R2 × (N - ι b - 1)** | see below |
| 3 | P3 → P4: `iter_swap(m, b)` | **R3** | see below |
| 4 | P4 → P1: `++b` | stutter | `ι' b = ι b + 1`, so `α(P1) = Outer(â, ι b + 1, N - ι b - 1) = α(P4)` |
| 5 | P1 → P5: `b != e` is false | **R4** | see below |

Rows 1, 4 and 5 are iterator operations and leave `x` unchanged by
(H-iter).

**Row 2 (R1, R2…).** Let `p := ι b`. Before the step,
`α = Outer(â, p, N - p)` and `p < N` (Lemma C), so `N - p = S len'` with
`len' = N - p - 1`. R1 goes to `Inner(â, p, S len', p, p+1, len')`, and
Lemma S1 goes on with `len'` R2 steps to
`Inner(â, p, S len', find_min_index â p (p+1) len', N, 0)`. After the step,
`x' = x` by (H-min.2), and `ι m = find_min_index â p (p+1) len'` by
Corollary G. So `α(P3)` is that configuration.

**Row 3 (R3).** Before the step, with `p := ι b` and `q := ι m`,
`α = Inner(â(x), p, N - p, q, N, 0)` and `p ≤ q < N` (Lemma C), so
`N - p = S len'` with `len' = N - p - 1`. The R3 target is
`Outer(swap (â(x)) p q, p + 1, len')`. After the step,
`α(P4) = Outer(â(x'), p + 1, N - p - 1)`, so it remains to show
`â(x') = swap (â(x)) p q` pointwise. Fix `k`.

- `k ≥ N`: both sides are `pad`, because `k ≠ p` and `k ≠ q` since both are
  `< N`.
- `k = p`: `swap` gives `â(x) q = x[q]`. By (H-swap) applied to
  `iter_swap(m, b)`, `x'[p] = x[q]`. If `q = p`, (H-swap) gives `x' = x`,
  and `x[p] = x[q]` trivially.
- `k = q ≠ p`: `swap` gives `x[p]`, and (H-swap) gives `x'[q] = x[p]`.
- any other `k < N`: `swap` gives `x[k]`, and (H-swap) gives `x'[k] = x[k]`.

The C++ argument order `(m, b)` is the reverse of the Rocq `(i, j)`. It
does not matter, because (H-swap) and `swap` are both symmetric in their two
positions.

**Row 5 (R4).** The test is false, so `ι b = N` (H-iter) and
`α(P1) = Outer(â, N, 0)`. R4 gives `Done(â)`, which is `α(P5)` because
`x' = x`.

> **Lemma R (refinement).** If `σ → σ'` is a C++ step between reachable
> states, then either `α(σ') = α(σ)`, or `α(σ) →⁺ α(σ')` by a nonempty
> finite sequence of R1 to R4 steps.

*Proof.* The rows of §4.3 cover every step allowed by the control flow at
every point, and each row was checked above. ∎

## 5. Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-less), (H-min) and (H-swap),
> and `N > 0`. Then `selection_sort(b₀, e, less)` terminates, and
> `x_f[k] = sort a₀ N k` for every `k < N`. Consequently:
> 1. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 2. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 3. **frame:** no element outside `[b₀, e)` is modified.

*Proof.*

*Simulation.* Take any C++ execution `σ₀ → σ₁ → …` starting at P1 with
`ι(b) = 0` and contents `x₀`. Then `α(σ₀) = Outer(a₀, 0, N)`. By Lemma R,
dropping the stutter steps and replacing each other step by its machine
steps gives a run of the Rocq machine from `Outer(a₀, 0, N)`. By determinism
and the Corollary to Lemma S2, that run is a prefix of the unique run ending
in `Done(sort a₀ N)`.

*Termination.* The Rocq run is finite (Lemma S2), and every non-stutter C++
step makes at least one machine step. Along the C++ execution there are at
most 2 consecutive stutter steps: row 4 then row 1, which is followed by
row 2. Also, every C++ state other than P5 has an enabled step that
completes: the control flow is total, every iterator passed to
`min_element` and `iter_swap` is in `[b₀, e)` by Lemma C, and the calls
return normally by (H-min.3) and (H-swap). So the C++ execution is finite,
and its final state is at P5. P5 is the only point whose image is a `Done`
configuration, and `Done` has no transition, so the machine run is the whole
run to `Done(sort a₀ N)`. Hence `â(x_f) = sort a₀ N`. For `k < N` this is
`x_f[k] = sort a₀ N k`.

*Correctness.* Lemma P makes `(A, leb)` a `TotalPreorder`, so
`sort_is_correct` from `SelectionProofs.v` applies to `a₀` and `N`. Write
`s` for `sort a₀ N`.

1. `sorted_until N s`: for `i ≤ j < N`, `leb (s i) (s j) = true`, that is
   `¬lt(x_f[j], x_f[i])`.
2. `∃ p, permutation_until N p a₀ s`: `p` maps `0..N` into `0..N`
   injectively, and `a₀ k = s (p k)` for `k < N`. Since `p k < N`, this is
   `x₀[k] = x_f[p k]`. An injective map of `0..N` into itself is a bijection,
   so `x_f` is a rearrangement of `x₀`.
3. `equal_after N a₀ s` only says the padding is kept, which is also Lemma M.
   The C++ frame property is separate: by (H-iter), (H-min.2) and (H-swap),
   no C++ step writes outside `[b₀, e)`. ∎

For `N = 0`, see §1.2.

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemma C (dereferenceable iterators for `min_element` and `iter_swap`); termination |
| (H-iter) | Lemma C; rows 1, 4 and 5; Corollary G (iterators with the same index are equal) |
| (H-less.1) `less` is a function of the values | defines `lt`, through which (H-min.1) is read in Corollary G |
| (H-less.2) `less` does not modify the range, and no element outside it | (H-min.2), hence `x' = x` in row 2 and the frame in §5 |
| (H-less.3) strict weak order | Lemma P: the `TotalPreorder` instance needed to state `sort` (Lemma S2), Lemma F (`leb_trans`), and `sort_is_correct` in §5 |
| (H-less.4) `less` returns normally | (H-min.3) |
| (H-min) result, comparisons, no other effect, returns normally | row 2 through Corollary G, the frame and termination in §5, §6.2 |
| (H-swap) exchanges, no other effect, returns normally | row 3, the frame and termination in §5 |

The strict-weak-order requirement is used more than in a step-by-step
proof of an explicit loop. `min_element` is specified by its result, the
first minimum, and Lemma F needs `leb_trans` to show that `find_min_index`
returns that index. It also makes `leb` a `TotalPreorder`, which is needed
before the machine can be identified with `sort` at all (Lemma S2), and,
through `sort_is_correct`, it turns "implements `sort`" into "sorts".

### 6.2 Step counts

Every R3 step is one `iter_swap` call, and there are `N` of them, including
self-swaps (`m == b`, in particular the last one). By (H-min.2), the call
of `min_element` at `ι b = p` makes `N - p - 1` comparisons, so there are
`(N-1) + (N-2) + … + 0 = N(N-1)/2` comparisons in total. This is also the
number of R2 steps, but since the standard does not say which comparisons
`min_element` makes, they are not matched one by one.

### 6.3 `selection_sort_indirect`

`selection_sort_indirect` has the same outer loop, with the call to
`min_element` replaced by an explicit loop
`I min = b; for (I i = std::next(b); i != e; ++i) if (less(i, min)) min = i;`,
and with `swap(min, b)` instead of `iter_swap`. Its inner loop can be
matched step by step: each `less(i, min)` call is one R2 step, because by
(K) the condition is true exactly when `¬(leb x[ι min] x[ι i])`, and both
keep the earlier index on ties. So Lemma F is not needed.

Its hypotheses come from elsewhere. The constraints are only
`std::invocable<IndirectLess&, I, I>` and
`std::invocable<IndirectSwap&, I, I>`, which do not require equality
preservation. So
(H-less.1) and (H-less.3) come from the precondition
`less(p, q) == r(*p, *q)` for a strict weak order `r`, with `lt := r`, and
the exchange part of (H-swap) and the self-swap case from the preconditions
"`swap(p, q)` exchanges `*p` and `*q`; `swap(p, p)` is a no-op". As above,
the frame of `less` (it is given iterator copies, and may write through
them), the frame of `swap`, and the normal returns are additional
assumptions.
