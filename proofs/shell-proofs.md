Note: LLM-generated file

# Refinement proof: `shell_sort_swap` implements `sort`

This document argues informally that `shell_sort_swap` in
`include/refine/shell_sort.hpp` implements `sort` from
`models/sorts/Shell.v`. The argument is a step-by-step refinement. Section 2
turns `sort` into a small-step machine. Section 4 gives an abstraction
function from C++ states to machine configurations, and checks that every
C++ step is either exactly one machine step or a stuttering step, which
leaves the abstract configuration unchanged. Section 5 combines this with
`sort_is_correct` from `models/sorts/ShellProofs.v`, so the C++ function
inherits sortedness, permutation and frame.

`shell_sort_swap_indirect`, which `shell_sort_swap` calls, is discussed on
its own in §6.4. `shell_sort_move` and `shell_sort_move_indirect` are
covered in `shell-move-proofs.md`, which reuses §1, §2 and Lemma F.

## 0. The two programs and conventions

### 0.1 C++ (`include/refine/shell_sort.hpp`, `include/refine/functional.hpp`)

`shell_sort_swap` wraps `less` into an iterator comparator and calls
`shell_sort_swap_indirect` with the default iterator swapper:

```cpp
template<std::integral N>
N compute_h(N len) {
  N h = 1;
  while (h < len/3) {
    h = 3*h + 1;
  }
  return h;
}

// precondition: bounded_range(b, e)
// precondition: iter_less(p, q) == r(*p, *q) for a strict weak order r
// precondition: iter_swap(p, q) exchanges *p and *q; swap(p, p) is a no-op
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         typename IterLess = rf::iter_less,
         typename IterSwap = rf::iter_swap>
  requires std::invocable<IterLess&, I, I> && std::invocable<IterSwap&, I, I> &&
           std::permutable<I>
void shell_sort_swap_indirect(I b, S e, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  if (b == e) return;
  for (auto h = rf::compute_h(e-b); h >= 1; h /= 3) {
    for (I i = b+h; i != e; ++i) {
      for (I j = i; j-b >= h && iter_less(j, j-h); j -= h) {
        iter_swap(j, j-h);
      }
    }
  }
}

// precondition: bounded_range(b, e)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void shell_sort_swap(I b, S e, Less less = {}) {
  rf::shell_sort_swap_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}
```

The two function objects come from `functional.hpp`. The second overload of
`iter_less_from`, which compares a value with an iterator, is not selected
here (Lemma W):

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

struct iter_swap {
  template<std::input_iterator I>
    requires std::indirectly_swappable<I>
  constexpr void operator()(I i, I j) const {
    std::ranges::iter_swap(i, j);
  }
};
```

The document covers `shell_sort_swap(b, e, less)` with an explicit `less`.
The default `less` only supplies an argument, and the range overload
forwards to this function, so they follow from it. `e` may be a sentinel:
the code only evaluates `b == e`, `e-b` and `i != e`, and (H-iter) states
what they mean.

Inside `shell_sort_swap_indirect`, called from `shell_sort_swap`, the name
`iter_less` denotes the wrapper, of type `detail::iter_less_from<I, Less>`,
returned by `make_iter_less`, and `iter_swap` denotes a value-initialized
`rf::iter_swap`. The member of the
wrapper is written `less*`, to distinguish it from the parameter `less` of
`shell_sort_swap`.

### 0.2 Rocq (`models/sorts/Common.v`, `models/sorts/Shell.v`)

`swap` is defined in `Common.v`:

```coq
Definition swap {A : Type} (a : ℕ → A) (i i' : ℕ) : ℕ → A :=
  λ k, if k =? i  then a i' else
       if k =? i' then a i  else
       a k.
```

The sort is defined in `Shell.v`, inside `Section Spec` with
`Context {A : Type} `{TotalPreorder A}`:

```coq
Fixpoint insert_before (a : ℕ → A) (i h fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => a
  | S fuel' =>
    if i <? h then
      a
    else
      (if ! (a (i-h) ≼? a i) then
        insert_before (swap a i (i-h)) (i-h) h fuel'
      else
        a)
  end.

Fixpoint h_sort (a : ℕ → A) (i h len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
      let a' := insert_before a i h (i+1) in
      h_sort a' (i+1) h len'
  end.

Fixpoint sort_impl (a : ℕ → A) (h len fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => a
  | S fuel' =>
    if 0 <? h then
      let a' := h_sort a h h (len-h) in
      sort_impl a' (h/3) len fuel'
    else
      a
  end.

Fixpoint compute_h (h len fuel : ℕ) : ℕ :=
  match fuel with
  | O => h
  | S fuel' =>
    if h <? len/3 then
      compute_h (3*h + 1) len fuel'
    else
      h
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  let h := compute_h 1 len (len/3) in
  sort_impl a h len h.
```

`!` is notation for `negb` (`Notations.v`) and `x ≼? y` for `leb x y`
(`TotalPreorder.v`), so the swap test of `insert_before` is
`negb (leb (a (i-h)) (a i))`, the form used below.

`ShellProofs.v` works in `Section Proofs` with
`Context {A : Type} `{TotalPreorder A}` and proves
`sort_is_correct : sort_correct (A:=A) sort`.

### 0.3 Notation

- `N` is `distance(b, e)`, the value of `e-b`. The template parameter `N` of
  the C++ `compute_h` is a type and is unrelated. It is never mentioned again.
- On naturals, `-` is truncated subtraction and `/` is floor division, as in
  Rocq. On the non-negative integers that occur in the C++ code, `/` is the
  same function.
- For an iterator `it` into `[b, e]`, `ι(it)` is `distance(b, it)`, its index.
- `p := ι(i)` is the position being inserted, and `c := ι(j)` the current
  position of the element being inserted.
- `x` is the current contents of the range: `x[k]` is the value `*(b+k)` for
  `k < N`. `x₀` is the contents on entry and `x_f` the contents on return.
- `h₀ := compute_h 1 N (N/3)`, the initial gap computed by the Rocq `sort`.
- `swap` is the Rocq function of `Common.v`, always written applied,
  `swap a i i'`. The C++ code exchanges elements with
  `std::ranges::iter_swap`, through `rf::iter_swap`.
- `a..b` is the half-open interval `[a, b)` of naturals.

### 0.4 Hypotheses

These are the semantic requirements of the concepts in the signature of
`shell_sort_swap`, plus its precondition comment, plus the assumptions
listed at the end. The precondition comments of `shell_sort_swap_indirect`
are not hypotheses here: Lemmas W and X below derive them for the two
function objects that `shell_sort_swap` passes.

- **(H-range)** `[b, e)` is a bounded range: `e` is reachable from `b` by
  `N` increments, and every `it` with `0 ≤ ι(it) < N` is dereferenceable.
- **(H-iter)** `I` models `random_access_iterator` and `S` models
  `sized_sentinel_for<I>`. For iterators in `[b, e]` and integers `n` such
  that the result stays in `[b, e]`: `ι(it + n) = ι(it) + n`,
  `ι(it - n) = ι(it) - n`, `it -= n` sets the index to `ι(it) - n`,
  `ι(++it) = ι(it) + 1`, `it₁ - it₂ = ι(it₁) - ι(it₂)`, and
  `it₁ == it₂ ⇔ ι(it₁) = ι(it₂)`. For the sentinel, `e - b = N` and
  `it == e ⇔ ι(it) = N` (so `b == e ⇔ N = 0` and `it != e ⇔ ι(it) ≠ N`).
  `e-b` has type `iter_difference_t<I>`. Copying (including passing by
  value), comparing, destroying and doing arithmetic on iterators leaves `x`
  unchanged and returns normally.
- **(H-ref)** For `0 ≤ ι(it) < N`, `*it` refers to element `ι(it)`: reading
  through it reads `x[ι it]`, and evaluating it leaves `x` unchanged. For
  `std::vector<int>::iterator`, `*it` is an `int&` and this is immediate. For
  proxy reference types it is an assumption about the proxy.
- **(H-less)** `Less` models `indirect_strict_weak_order<I>`, which is
  `indirect_strict_weak_order<I, I>` (the second argument defaults to the
  first). So, for an lvalue `l` of type `Less` and iterators `p`, `q` with
  `ι p, ι q < N`, `std::invoke(l, *p, *q)`
  1. depends only on the values `x[ι p]` and `x[ι q]`, and on the value of
     `l`. This is equality preservation (`regular_invocable`). For the
     object `less` passed to `shell_sort_swap`, write `lt(u, v)` for the
     resulting mathematical function `A → A → bool`.
  2. does not modify its arguments (`regular_invocable`), does not modify
     any other element of the range, and does not modify any element outside
     the range. Effects on state that is not an element of the underlying
     sequence, such as a comparison counter, are allowed.
  3. `lt` is a strict weak order: irreflexive, transitive, and incomparability
     (`¬lt(u,v) ∧ ¬lt(v,u)`) is transitive.
  4. returns normally: every call terminates and does not throw.
  5. Moving a `Less` object gives an object with the same value, and moving
     and destroying `Less` objects returns normally and modifies no element
     of the range and no element outside it.
- **(H-iter-swap)** For iterators `p`, `q` with `ι p ≠ ι q`, both `< N`,
  `std::ranges::iter_swap(p, q)` changes `x` to `x'` where
  `x'[ι p] = x[ι q]`, `x'[ι q] = x[ι p]`, `x'[k] = x[k]` for every other `k`,
  and modifies no element outside the range. Effects on state that is not an
  element of the underlying sequence, such as a swap counter in the element
  type, are allowed. Every call returns normally: it terminates and does not
  throw.

Only part of this is implied by the concepts and the precondition comment:

- (H-range) is the `bounded_range` precondition, and (H-iter) is the
  semantics of `random_access_iterator` and `sized_sentinel_for`.
- (H-less.1), (H-less.3), and "does not modify its arguments" in (H-less.2)
  are the semantic requirements of `indirect_strict_weak_order`, through
  `strict_weak_order` and `regular_invocable`. The operands of
  `std::invoke(l, *p, *q)` include `l`, so equality preservation covers the
  function object too.
- "Same value" in (H-less.5): `indirect_strict_weak_order` requires
  `copy_constructible<Less>`, hence `move_constructible<Less>`, whose
  semantics say that the moved-to object equals the source before the move.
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
- The frame part of (H-less.5): moving and destroying a `Less` modifies no
  element. The concepts do not restrict the effects of constructors and
  destructors on other objects.
- The frame parts of (H-iter-swap): `x'[k] = x[k]` for every other `k`, and
  no element outside the range is modified. "Exchanges the values" says what
  happens to those two values, not that nothing else changes.
- (H-less.4), the normal-return part of (H-less.5), and the last sentence of
  (H-iter-swap): the conclusions above describe the effect of a call that
  returns, and §5 needs every C++ step to complete.

(H-iter-swap) is only stated for distinct positions: the two positions
passed to it always differ by `h ≥ 1` (Lemma C).

### 0.5 The two function objects

> **Lemma W (`iter_less`).** Inside `shell_sort_swap_indirect`, for
> iterators `p`, `q` with `ι p, ι q < N`, the call `iter_less(p, q)` returns
> `lt(x[ι p], x[ι q])`, leaves `x` and `p`, `q` unchanged, modifies no element
> outside the range, and returns normally.

*Proof.* `iter_less` is the by-value parameter of
`shell_sort_swap_indirect`, initialized from the prvalue
`detail::iter_less_from<I, Less>{std::move(less)}` returned by
`make_iter_less<I>`, which is guaranteed copy elision. Its member `less*`
was obtained from the `less` of `shell_sort_swap` by two moves: into the
parameter of `make_iter_less`, then into the member. By (H-less.5), `less*`
has the same value as `less`, so by (H-less.1) it computes the same `lt`.

The call takes two arguments of type `I` (in the code, the lvalue `j` and
the prvalue `j-h`). The template `operator()(I1, I2)` deduces `I1 = I2 = I`
and is an exact match for both, by copies. The non-template `operator()`
takes `std::iter_value_t<I> const&` first, a different type, which an `I`
can reach at best by a derived-to-base or user-defined conversion; if it
cannot, that overload is not viable. Its second parameter is `I`, as in the
template. So the template has a better conversion sequence for the first
argument and the same one for the second, and it is selected
([over.match.best]); the preference for non-templates only breaks ties. The
body copies `p` and `q` (H-iter), evaluates `*i` and `*j` (H-ref), and calls
`std::invoke(less*, *i, *j)` on the lvalue member, with arguments of type
`iter_reference_t<I>`. That is the call form of (H-less), so the result is
`lt(x[ι p], x[ι q])`, `x` is unchanged and nothing outside the range is
modified (H-less.2), and it returns normally (H-less.4). The caller's `p`
and `q` were passed by value, so they are unchanged. ∎

> **Lemma X (`iter_swap`).** Inside `shell_sort_swap_indirect`, for
> iterators `p`, `q` with `ι p ≠ ι q`, both `< N`, the call
> `iter_swap(p, q)` has the effect of (H-iter-swap) on `x`, leaves `p` and
> `q` unchanged, and returns normally.

*Proof.* `iter_swap` is a value-initialized `rf::iter_swap`, which has no
state. Its `operator()` is constrained by `indirectly_swappable<I>`, which
`permutable<I>` implies. It takes copies of `p` and `q` (H-iter) and calls
`std::ranges::iter_swap` on them, which is (H-iter-swap). The caller's `p`
and `q` were passed by value, so they are unchanged. ∎

Constructing, moving and destroying the `rf::iter_swap` object touch no
element: it is an empty class with implicit special members.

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
lt(x[c], x[c-h]) = negb (leb (x[c-h]) (x[c]))                     (K)
```

It holds by definition of `leb`, for any boolean `lt`. The right-hand side is
the swap test of `insert_before a c h (S f')` when `c ≥ h`. The step
correspondence of §4 uses only (K), but Lemma P is still needed for the
refinement: `insert_before`, `h_sort`, `sort_impl` and `sort` take a
`TotalPreorder A` instance, so Lemma S3, which links the machine of §2 to
`sort`, only makes sense once Lemma P supplies that instance. §5 uses
Lemma P a second time, to apply `sort_is_correct`.

### 1.2 The empty range and the initial Rocq array

**The case `N = 0`.** The C++ function takes two steps: building the
wrapper and entering `shell_sort_swap_indirect` (W0 in §3), and the test
`b == e`, which is true. It then returns without reading or writing any
element (H-iter, H-less.5). Every conclusion of §5 is about indices
`k < N`, so it holds vacuously, and the frame holds because nothing is
written. For the record, `sort a 0 = a`: `compute_h 1 0 0 = 1`,
`h_sort a 1 1 (0-1) = h_sort a 1 1 0 = a`, and `sort_impl a 0 0 0 = a`. In
the machine of §2 this evaluation takes three steps (R1, R5, R3), so it is
not covered by the step correspondence of §4. That section assumes
`N ≥ 1`. §6.3 explains why the guard `if (b == e) return;` is needed.

**The case `N ≥ 1`.** `a : ℕ → A` is total, while the C++ range has `N`
elements. Let `pad := x₀[0]`. For contents `x`, the abstract array is

```
â(x) := λ k, if k <? N then x[k] else pad
```

and `a₀ := â(x₀)`.

### 1.3 The initial gap

> **Lemma H (gap).** Let `N ≥ 0`.
> 1. The C++ call `compute_h(N)` terminates and returns `h₀`.
> 2. If `N ≥ 1`, then `1 ≤ h₀ ≤ N`.
> 3. No arithmetic in `compute_h` overflows. The call reads and writes no
>    element of the range.

*Proof.* Write `L(h)` for the value returned by the C++ loop when it starts
with `h`. The loop terminates: while `h < N/3`, it replaces `h` by
`3h + 1 > h`, so `N/3 - h` decreases strictly. The C++ `len/3` is `N/3`,
because `N ≥ 0`.

1. By induction on `fuel`: for all `h`, if `h + fuel ≥ N/3`, then
   `compute_h h N fuel = L(h)`.
   - `fuel = 0`: then `h ≥ N/3`, so the loop exits at once and
     `L(h) = h = compute_h h N 0`.
   - `fuel = S f`, `h < N/3`: then `compute_h h N (S f) = compute_h (3h+1) N f`.
     Since `(3h+1) + f ≥ h + 1 + f = h + fuel ≥ N/3`, the induction hypothesis
     gives `L(3h+1)`. That is `L(h)`, because the loop does one iteration.
   - `fuel = S f`, `h ≥ N/3`: both sides are `h`.

   The C++ call starts with `h = 1`, and `1 + N/3 ≥ N/3`, so it returns
   `L(1) = compute_h 1 N (N/3) = h₀`.
2. `h` starts at 1 and only grows, so `h₀ ≥ 1`. If the loop never iterates,
   `h₀ = 1 ≤ N`. Otherwise `h₀ = 3h' + 1` for the last `h'` with
   `h' < N/3`, so `h' + 1 ≤ N/3` and
   `h₀ = 3(h' + 1) - 2 ≤ 3(N/3) - 2 ≤ N - 2`.
3. The argument `e-b` is `N`, a value of `iter_difference_t<I>`. Every
   value of `h`, including each `3h + 1`, is at most `max(1, N)`, by the
   bound in 2. `compute_h` only touches its own locals. ∎

The template parameter of `compute_h` is deduced as the type of `e-b`, which
is `iter_difference_t<I>` (H-iter). So `auto h` has the same type as the
differences `j-b`, and `b+h`, `j-h` and `j -= h` are the iterator
arithmetic of (H-iter), with no conversion.

## 2. Rocq small-step semantics

`sort` is a function, so to say "one Rocq step" we unfold its evaluation
into a transition system. Each transition is one unfolding (δ/ι-reduction)
of `insert_before`, `h_sort` or `sort_impl`. Unfolding the non-recursive
`sort` itself, including its `let h := compute_h …`, is not counted as a
step. The machine starts at `Pass(a₀, h₀, h₀)`, because
`sort a₀ N = sort_impl a₀ h₀ N h₀`. Throughout, `len` of `sort_impl` is the
fixed number `N`, because `sort_impl` passes it unchanged.

**Configurations.**

- `Pass(a, h, F)` means that `sort_impl a h N F` is being evaluated.
- `HS(a, h, F', i, len)` means that `h_sort a i h len` is being evaluated as
  the `let a' := …` of `sort_impl a h N (S F')`.
- `IB(a, h, F', i, len, c, f)` means that `insert_before a c h f` is being
  evaluated as the `let a' := …` of `h_sort a i h len`, inside the same
  `sort_impl` call as `HS`. Here `c` is the current position of the element
  being inserted.
- `Done(a)` means that the result is `a`.

Write `t(a, c, h) := negb (leb (a (c-h)) (a c))`. This is the swap test of
`insert_before a c h (S f')` when `c ≥ h`.

**Transitions.**

| name | from | to | side condition |
|---|---|---|---|
| R1 | `Pass(a, h, S F')` | `HS(a, h, F', h, N - h)` | `0 < h` |
| R2 | `Pass(a, h, S F')` | `Done(a)` | `h = 0` |
| R3 | `Pass(a, h, 0)` | `Done(a)` | |
| R4 | `HS(a, h, F', i, S len')` | `IB(a, h, F', i, S len', i, i+1)` | |
| R5 | `HS(a, h, F', i, 0)` | `Pass(a, h/3, F')` | |
| R6 | `IB(a, h, F', i, len, c, S f')` | `IB(swap a c (c-h), h, F', i, len, c-h, f')` | `c ≥ h` and `t(a, c, h) = true` |
| R7 | `IB(a, h, F', i, S len', c, S f')` | `HS(a, h, F', i+1, len')` | `c ≥ h` and `t(a, c, h) = false` |
| R8 | `IB(a, h, F', i, S len', c, S f')` | `HS(a, h, F', i+1, len')` | `c < h` |
| R9 | `IB(a, h, F', i, S len', c, 0)` | `HS(a, h, F', i+1, len')` | |

- R1 is the `S fuel'` branch of `sort_impl` with a true test `0 <? h`, up to
  the `let a'`. R2 is the same branch with a false test, which returns `a`.
  R3 is the `O` branch of `sort_impl`.
- R4 is the `S len'` branch of `h_sort`, up to the `let a'`. R5 is the `O`
  branch of `h_sort`, which returns `a`, followed by the `let a' := a` and
  the tail call `sort_impl a' (h/3) N F'`.
- R6 is the `S fuel'` branch of `insert_before` with `i <? h` false and a
  true swap test, which makes the tail call. R7 is the same branch with a
  false swap test, which returns `a`, followed by the `let a' := a` and the
  tail call of `h_sort`. R8 is the same branch with `i <? h` true, followed
  by the same tail call. R9 is the `O` branch of `insert_before`, followed by
  the same tail call. §4 shows that R9 is never used.

An `IB` configuration is only created by R4, with `len = S len'`, and R6
keeps `len`. So in every `IB` configuration `len` is a successor, and
exactly one of R6 to R9 applies. The left-hand sides and side conditions of
the other rules are also exhaustive and disjoint, so the machine is
deterministic. No transition leaves the configuration unchanged: R6 lowers
`f`, and every other rule changes the kind of configuration (`Pass`, `HS`,
`IB` or `Done`).

> **Lemma S1.**
> `IB(a, h, F', i, S len', c, f) →* HS(insert_before a c h f, h, F', i+1, len')`.

*Proof.* Induction on `f`, generalizing `a` and `c`.

- `f = 0`: one R9 step reaches `HS(a, h, F', i+1, len')`, and
  `insert_before a c h 0 = a`.
- `f = S f'` and `c < h`: one R8 step, and `insert_before a c h (S f') = a`
  because `c <? h` is true.
- `f = S f'`, `c ≥ h` and `t(a, c, h) = true`: one R6 step gives
  `IB(swap a c (c-h), h, F', i, S len', c-h, f')`. The induction hypothesis
  reaches `HS(insert_before (swap a c (c-h)) (c-h) h f', h, F', i+1, len')`.
  By the `S` branch with a true test, this is
  `HS(insert_before a c h (S f'), h, F', i+1, len')`.
- `f = S f'`, `c ≥ h` and `t(a, c, h) = false`: one R7 step, and
  `insert_before a c h (S f') = a`. ∎

> **Lemma S2.** `HS(a, h, F', i, len) →* Pass(h_sort a i h len, h/3, F')`.

*Proof.* Induction on `len`, generalizing `a` and `i`. For `len = 0`, one R5
step reaches `Pass(a, h/3, F')`, and `h_sort a i h 0 = a`. For
`len = S len'`:

- R4 goes to `IB(a, h, F', i, S len', i, i+1)`.
- Lemma S1 goes to `HS(insert_before a i h (i+1), h, F', i+1, len')`.
- The induction hypothesis reaches
  `Pass(h_sort (insert_before a i h (i+1)) (i+1) h len', h/3, F')`. By the
  `S` branch of `h_sort`, this is `Pass(h_sort a i h (S len'), h/3, F')`. ∎

> **Lemma S3 (adequacy).** `Pass(a, h, F) →* Done(sort_impl a h N F)`.

*Proof.* Induction on `F`, generalizing `a` and `h`.

- `F = 0`: one R3 step reaches `Done(a)`, and `sort_impl a h N 0 = a`.
- `F = S F'` and `h = 0`: one R2 step, and `sort_impl a 0 N (S F') = a`
  because `0 <? 0` is false.
- `F = S F'` and `0 < h`: R1 goes to `HS(a, h, F', h, N - h)`. Lemma S2 goes
  to `Pass(h_sort a h h (N - h), h/3, F')`. The induction hypothesis reaches
  `Done(sort_impl (h_sort a h h (N - h)) (h/3) N F')`. By the `S` branch of
  `sort_impl`, this is `Done(sort_impl a h N (S F'))`. ∎

**Corollary.** `Pass(a₀, h₀, h₀) →* Done(sort a₀ N)`. Since the machine is
deterministic, this is the only maximal run from `Pass(a₀, h₀, h₀)`.

## 3. C++ small-step semantics

`compute_h` is treated as one step (below), and `make_iter_less`,
`rf::iter_swap` and the wrapper's `operator()` are covered by Lemmas W and X.
What remains is the body of `shell_sort_swap` and the body of
`shell_sort_swap_indirect`, which `shell_sort_swap` calls once, as its last
action. A C++ state is a program point together with:

- `x`;
- the variable `h` and the ghost variable `k` (below);
- the indices `ι(i)` and `ι(j)` of the live loop iterators;
- the function objects `iter_less` and `iter_swap` (which no step changes).

The program points are the following.

| point | about to execute |
|---|---|
| W0 | `rf::make_iter_less<I>(std::move(less))` and the call to `shell_sort_swap_indirect` (entry of `shell_sort_swap`) |
| S0 | test `b == e` (entry of `shell_sort_swap_indirect`) |
| S1 | `auto h = rf::compute_h(e-b)`, and the ghost update `k := 0` |
| S2 | outer test `h >= 1` |
| H0 | `I i = b+h` |
| H1 | middle test `i != e` |
| J0 | `I j = i` |
| J1 | `j-b >= h`, the left operand of `&&` |
| J2 | `iter_less(j, j-h)`, the right operand of `&&` |
| J3 | `iter_swap(j, j-h)` |
| J4 | `j -= h` |
| H2 | `++i` |
| S3 | `h /= 3`, and the ghost update `k := k + 1` |
| S4 | return from `shell_sort_swap_indirect` and `shell_sort_swap` |

A step is the execution of the statement or expression at one program point.
The control flow is:

- W0 → S0;
- S0 → S4 if `b == e`, else S0 → S1; S1 → S2;
- S2 → H0 if `h >= 1`, else S2 → S4;
- H0 → H1; H1 → J0 if `i != e`, else H1 → S3;
- J0 → J1; J1 → J2 if `j-b >= h`, else J1 → H2 (`&&` does not evaluate
  `iter_less`);
- J2 → J3 if `iter_less(j, j-h)`, else J2 → H2;
- J3 → J4; J4 → J1; H2 → H1; S3 → S2.

When control leaves the inner loop (J1 → H2, J2 → H2), `j` goes out of
scope, and when it leaves the middle loop (H1 → S3), `i` does. The
temporaries `j-h` at J2 and J3 are destroyed at the end of their full
expressions. By (H-iter) none of this changes `x`. The return at S4
destroys `iter_less` and `iter_swap` and, in `shell_sort_swap`, the moved-from
`less`. By (H-less.5) this returns normally and changes no element. The
execution ends when this return completes.

**The call to `compute_h`.** We count `compute_h(e-b)` as the single step
S1 → S2. Its body reads and writes only locals of `compute_h`, so each of its
internal steps would be a stutter. Counting it as one step only shortens the
stutter chains. Lemma H says that it terminates and returns `h₀`.

**The ghost variable `k`.** `k` counts the completed passes. It is an
auxiliary variable: the program never reads it, so adding it changes neither
the control flow nor `x`, and every execution of the original function is
the projection of exactly one execution with `k`. It is needed because the
Rocq outer fuel, `h₀ - k`, is not otherwise a function of the C++ state.

> **Lemma C (C++ invariant).** If `N ≥ 1`, then in every reachable state:
> - S1: `N ≥ 1`.
> - S2: `h = h₀ / 3^k`, so `0 ≤ h ≤ h₀ ≤ N`.
> - H0, H1, H2, S3 and every J point: `1 ≤ h = h₀ / 3^k ≤ N` and `k < h₀`.
> - H1: `h ≤ ι(i) ≤ N`.
> - H2 and every J point: `h ≤ ι(i) < N`.
> - J1: `0 ≤ ι(j) ≤ ι(i)`.
> - J2, J3, J4: `h ≤ ι(j) ≤ ι(i)`.
> - J3: `lt(x[ι j], x[ι j - h])`.
>
> In particular `b+h` at H0 is valid, `j-h` at J2 and J3 is in `[b, e)`,
> `j -= h` at J4 and `++i` at H2 stay in `[b, e]`, Lemma W applies at J2 and
> Lemma X at J3, and the two positions passed to `iter_swap` are distinct,
> both `< N`. Every integer that occurs lies in `0..N+1`, so nothing
> overflows.

*Proof.* Induction on the length of the execution: we show that each step
of §3 leads from a state satisfying the invariant to one that does. The
index facts come from (H-iter). `iter_less` and `iter_swap` leave `j`
unchanged (Lemmas W and X), so they cannot break an index fact.

- S0 → S1: the test `b == e` is false, so `N ≥ 1` (H-iter).
- S1 → S2: `h = h₀` (Lemma H) and `k = 0`, so `h = h₀ / 3^0`, and
  `h₀ ≤ N` by Lemma H.
- S2 → H0: the test gives `h ≥ 1`. Since `h₀ / 3^k ≥ 1`, `3^k ≤ h₀`, and
  `k < 3^k`, so `k < h₀`.
- H0 → H1: `h ≤ N`, so `b+h` is valid and `ι(i) = h`.
- H1 → J0: the test `i != e` is true, so `ι(i) ≠ N`, and with `ι(i) ≤ N`
  this gives `ι(i) < N`.
- H1 → S3: nothing that the invariant mentions at S3 changes.
- J0 → J1: `ι(j) = ι(i)`.
- J1 → J2: `j-b` is `ι(j)` (H-iter), and the test gives `ι(j) ≥ h`.
- J2 → J3: `0 ≤ ι(j)-h < ι(j) < N`, so `j-h` is in `[b, e)`, and Lemma W
  applies. The condition was true, so `lt(x[ι j], x[ι j - h])`, and `x` and
  `j` are unchanged.
- J3 → J4: `j` is unchanged (Lemma X).
- J4 → J1: `ι(j) ≥ h`, so `j -= h` gives `ι'(j) = ι(j) - h ≥ 0`, and
  `ι'(j) < ι(j) ≤ ι(i)`.
- J1 → H2, J2 → H2: `i` is unchanged, so H2 inherits `h ≤ ι(i) < N`.
- H2 → H1: `ι(i) < N`, so `++i` gives `ι'(i) = ι(i) + 1 ≤ N`, and
  `ι'(i) ≥ h`.
- S3 → S2: `h' = h/3 = (h₀ / 3^k) / 3 = h₀ / 3^(k+1)`, using
  `(n/a)/b = n/(a·b)`, and `k' = k + 1`.

The consequences follow directly. The integers are `N`, `h`, `k`, `ι(i)`,
`ι(j)` and the differences `j-b`, and the bounds above put them in
`0..N+1`. ∎

`N ≥ 1` is used in exactly one place: `h ≤ h₀ ≤ N` at H0, which makes
`b+h` valid.

## 4. Abstraction function and step correspondence

### 4.1 The abstraction function α

Assume `N ≥ 1`. Write `â` for `â(x)` with the current contents `x`,
`p := ι(i)`, `c := ι(j)`, and

```
φ(d) := p + 1 - (p - d)/h
```

for the fuel of `insert_before` when the element being inserted is at
position `d`.

| point | α(state) |
|---|---|
| W0, S0, S1 | `Pass(â, h₀, h₀)` |
| S2, H0 | `Pass(â, h, h₀ - k)` |
| H1, J0 | `HS(â, h, h₀ - k - 1, p, N - p)` |
| J1, J2, J3 | `IB(â, h, h₀ - k - 1, p, N - p, c, φ(c))` |
| J4 | `IB(â, h, h₀ - k - 1, p, N - p, c - h, φ(c - h))` |
| H2 | `HS(â, h, h₀ - k - 1, p + 1, N - p - 1)` |
| S3 | `Pass(â, h/3, h₀ - k - 1)` |
| S4 | `Done(â)` |

At S2 and H0, `i` does not exist, and α does not mention it. At H1 and J0,
`j` does not exist.

Three points of the C++ code are one statement behind the machine, and α
shows the configuration after that statement. This is the device used at P8
in `insertion-proofs.md`.

- At J4, `iter_swap` has run but `j -= h` has not. α shows the new position
  `c - h`.
- At H2, the insertion is over but `++i` has not run. α shows `p + 1`.
- At S3, the pass is over but `h /= 3` and `k := k + 1` have not run. α
  shows `h/3` and `h₀ - k - 1`.

> **Lemma F (fuel).** Assume `N ≥ 1`, at an H or J point.
> 1. `h₀ - k = S (h₀ - k - 1)`.
> 2. For `0 ≤ d ≤ p`: `φ(p) = p + 1` and `φ(d) ≥ d + 1 ≥ 1`.
> 3. For `h ≤ d ≤ p`: `φ(d - h) = φ(d) - 1`, and `φ(d) = S (φ(d) - 1)`.

*Proof.*
1. `k < h₀` by Lemma C.
2. `(p - p)/h = 0`. Since `h ≥ 1`, `(p - d)/h ≤ p - d`, so
   `φ(d) ≥ p + 1 - (p - d) = d + 1`. No subtraction is truncated, because
   `(p - d)/h ≤ p < p + 1`.
3. `(p - (d - h))/h = (p - d + h)/h = (p - d)/h + 1`, so
   `φ(d - h) = p + 1 - ((p - d)/h + 1) = φ(d) - 1`. By 2, `φ(d) ≥ 1`. ∎

So `φ` is the fuel of `insert_before`. It starts at `p + 1`, the `i+1` that
`h_sort` passes, and goes down by one per swap. By Lemma F.2 it never
reaches 0 while the inner loop is running, so R9 is never used.

### 4.2 Step table

`x'` and `ι'` are the values after the step. A step not marked R1 to R8 is a
stutter: we check `α(post) = α(pre)`. A step marked Rn is checked against
the transition `α(pre) →Rn α(post)`.

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | W0 → S0: build the wrapper, call | stutter | moves of `less` and the empty `iter_swap` leave `x` unchanged (H-less.5) |
| 2 | S0 → S1: `b == e` is false | stutter | test only; gives `N ≥ 1` |
| 3 | S1 → S2: `h = compute_h(e-b)`, `k := 0` | stutter | `h = h₀` (Lemma H), so `α(S2) = Pass(â, h₀, h₀ - 0) = α(S1)` |
| 4 | S2 → H0: `h >= 1` is true | stutter | test only |
| 5 | S2 → S4: `h >= 1` is false | **R2** or **R3** | see below |
| 6 | H0 → H1: `I i = b+h` | **R1** | see below |
| 7 | H1 → J0: `i != e` is true | stutter | test only; gives `p < N` |
| 8 | H1 → S3: `i != e` is false | **R5** | see below |
| 9 | J0 → J1: `I j = i` | **R4** | see below |
| 10 | J1 → J2: `j-b >= h` is true | stutter | test only; gives `c ≥ h` |
| 11 | J1 → H2: `j-b >= h` is false | **R8** | see below |
| 12 | J2 → J3: `iter_less(j, j-h)` is true | stutter | `x' = x` and `j` unchanged (Lemma W) |
| 13 | J2 → H2: `iter_less(j, j-h)` is false | **R7** | see below |
| 14 | J3 → J4: `iter_swap(j, j-h)` | **R6** | see below |
| 15 | J4 → J1: `j -= h` | stutter | `c' = c - h`, so `α(J1) = IB(…, c - h, φ(c - h)) = α(J4)` |
| 16 | H2 → H1: `++i` | stutter | `p' = p + 1`, so `α(H1) = HS(â, h, h₀ - k - 1, p + 1, N - p - 1) = α(H2)` |
| 17 | S3 → S2: `h /= 3`, `k := k + 1` | stutter | `α(S2) = Pass(â, h/3, h₀ - (k + 1)) = α(S3)` |

The step S0 → S4 is not reachable when `N ≥ 1`. The case `N = 0` is §1.2.

In every stutter row, `x' = x`. Rows 2, 4, 7, 10, 15, 16 and 17 are tests
and arithmetic on iterators and integers, which leave `x` unchanged by
(H-iter). Row 1 moves `Less` objects (H-less.5) and copies an empty class.
Row 3 is the call to `compute_h` (Lemma H). Row 12 is a call to `iter_less`,
covered by Lemma W.

**Row 5 (R2 or R3).** The test gives `h = 0`, so `α(S2) = Pass(â, 0, h₀ - k)`.
If `h₀ - k = 0`, R3 applies, and otherwise R2 applies. Both go to `Done(â)`,
which is `α(S4)` because `x' = x`. R3 happens exactly when `h₀ = 1`, that is
when `N ≤ 5`. The single pass then uses up the fuel `h₀ = 1`.

**Row 6 (R1).** Before the step, `α(H0) = Pass(â, h, h₀ - k)`. Lemma C gives
`0 < h ≤ N`, and Lemma F.1 gives `h₀ - k = S (h₀ - k - 1)`. So R1 applies
and gives `HS(â, h, h₀ - k - 1, h, N - h)`. After the step, `ι(i) = h`
(H-iter) and `x' = x`, so `α(H1)` is that configuration.

**Row 8 (R5).** The test is false, so `p = N` (H-iter), and
`α(H1) = HS(â, h, h₀ - k - 1, N, 0)`. R5 gives `Pass(â, h/3, h₀ - k - 1)`,
which is `α(S3)` because nothing changes.

**Row 9 (R4).** Before the step, `α(J0) = HS(â, h, h₀ - k - 1, p, N - p)`,
and `p < N` (Lemma C), so `N - p = S (N - p - 1)`. R4 gives
`IB(â, h, h₀ - k - 1, p, N - p, p, p + 1)`. After the step, `c = ι(j) = p`
because `j` is a copy of `i`, and `x' = x` (H-iter). So
`α(J1) = IB(â, h, h₀ - k - 1, p, N - p, p, φ(p))`, and `φ(p) = p + 1` by
Lemma F.2.

**Row 11 (R8).** `j-b` is `c` (H-iter), and the test is false, so `c < h`.
`α(J1) = IB(â, h, h₀ - k - 1, p, N - p, c, φ(c))`, where
`N - p = S (N - p - 1)` because `p < N`, and `φ(c)` is a successor by
Lemma F.2. So R8 applies and gives `HS(â, h, h₀ - k - 1, p + 1, N - p - 1)`,
which is `α(H2)` because nothing changes.

**Row 13 (R7).** By Lemma C, `h ≤ c ≤ p < N`. So
`α(J2) = IB(â, h, h₀ - k - 1, p, S (N - p - 1), c, φ(c))`, `φ(c)` is a
successor (Lemma F.2), and the R7 side condition is `c ≥ h` and
`t(â, c, h) = negb (leb (â (c-h)) (â c)) = false`. Since `c - h, c < N`,
`â (c-h) = x[c-h]` and `â c = x[c]`. By Lemma W, the C++ condition is
`lt(x[c], x[c-h])`, which is `t(â, c, h)` by (K). It is false, so the side
condition holds. By Lemma W, `x' = x`. The R7 target is
`HS(â, h, h₀ - k - 1, p + 1, N - p - 1)`, which is `α(H2)`.

**Row 14 (R6).** By Lemma C at J3, `h ≤ c ≤ p < N` and
`lt(x[c], x[c-h])`. So
`α(J3) = IB(â(x), h, h₀ - k - 1, p, N - p, c, φ(c))`, with
`φ(c) = S (φ(c) - 1)` by Lemma F.3, and by (K) the R6 side condition
`t(â(x), c, h) = true` holds. The R6 target is
`IB(swap (â(x)) c (c-h), h, h₀ - k - 1, p, N - p, c - h, φ(c) - 1)`. After
the step, control is at J4 with contents `x'`, and `j` is unchanged
(Lemma X), so `α(J4) = IB(â(x'), h, h₀ - k - 1, p, N - p, c - h, φ(c - h))`.
By Lemma F.3, `φ(c - h) = φ(c) - 1`. It remains to show
`â(x') = swap (â(x)) c (c-h)` pointwise. Unfold
`swap a c (c-h) k = if k =? c then a (c-h) else if k =? c-h then a c else a k`
and fix `k`. Lemma X applies with `ι p = c` and `ι q = c - h`, because
`c ≠ c - h` (`h ≥ 1`) and both are `< N`.

- `k ≥ N`: both sides are `pad`, because `k ≠ c` and `k ≠ c - h`.
- `k = c`: `swap` gives `â(x) (c-h) = x[c-h]`, and (H-iter-swap) gives
  `x'[c] = x[c-h]`.
- `k = c - h`: `swap` gives `â(x) c = x[c]`, and (H-iter-swap) gives
  `x'[c-h] = x[c]`.
- any other `k < N`: `swap` gives `x[k]`, and (H-iter-swap) gives
  `x'[k] = x[k]`.

> **Lemma R (refinement).** Assume `N ≥ 1`. If `σ → σ'` is a C++ step
> between reachable states, then either `α(σ') = α(σ)`, or `α(σ) → α(σ')`
> is exactly one of R1 to R8.

*Proof.* The rows of §4.2 cover every step allowed by the control flow of §3
at every point, except S0 → S4, which is not reachable when `N ≥ 1`. Each
row was checked above. ∎

## 5. Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-ref), (H-less) and
> (H-iter-swap). Then `shell_sort_swap(b, e, less)` terminates. If `N ≥ 1`,
> `x_f[k] = sort a₀ N k` for every `k < N`. Consequently, for every `N`:
> 1. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 2. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 3. **frame:** no element outside `[b, e)` is modified.

*Proof.* If `N = 0`, the function returns after the steps W0 → S0 → S4 and
writes nothing. 1 and 2 are vacuous, and 3 holds (§1.2). From here on,
assume `N ≥ 1`.

*Simulation.* Take any C++ execution `σ₀ → σ₁ → …` starting at W0 with
contents `x₀`. Then `α(σ₀) = Pass(a₀, h₀, h₀)`. By Lemma R, the sequence
`α(σ₀), α(σ₁), …`, with repeated entries merged, is a run of the Rocq machine
from `Pass(a₀, h₀, h₀)`. Merging loses no machine step, because no
transition of §2 leaves the configuration unchanged. So two equal
consecutive entries always come from a stutter step. By determinism and the
Corollary to Lemma S3, that run is a prefix of the unique run ending in
`Done(sort a₀ N)`.

*Termination.* The Rocq run is finite (Lemma S3). The stutter steps of
§4.2 form no cycle, so there are at most 4 consecutive stutter steps. The
longest chain is W0 → S0 → S1 → S2 → H0. The others are J4 → J1 → J2 → J3
(3 steps), S3 → S2 → H0 and H2 → H1 → J0 (2 steps), and the pieces H1 → J0
after R1 and J1 → J2 → J3 after R4. Also, every C++ state other than S4 has
an enabled step that completes, and so does the return at S4:

- the control flow is total;
- `compute_h` terminates (Lemma H);
- every iterator operation is valid by Lemma C, and returns normally
  (H-iter);
- the `iter_less` and `iter_swap` calls return normally by Lemmas W and X;
- moving and destroying the function objects returns normally by
  (H-less.5).

So the C++ execution is finite, and its final state is at S4. S4 is the only
point whose image is a `Done` configuration. Hence
`α(σ_final) = Done(â(x_f))`, so `â(x_f) = sort a₀ N`. For `k < N` this is
`x_f[k] = sort a₀ N k`.

*Correctness.* Lemma P makes `(A, leb)` a `TotalPreorder`, so
`sort_is_correct` from `ShellProofs.v` applies to `a₀` and `N`. Write `s`
for `sort a₀ N`.

1. `sorted_until N s`: for `i ≤ j < N`, `leb (s i) (s j) = true`, that is
   `¬lt(x_f[j], x_f[i])`.
2. `∃ p, permutation_until N p a₀ s`: `p` maps `0..N` into `0..N`
   injectively, and `a₀ k = s (p k)` for `k < N`. Since `p k < N`, this is
   `x₀[k] = x_f[p k]`. An injective map of `0..N` into itself is a bijection,
   so `x_f` is a rearrangement of `x₀`.
3. `equal_after N a₀ s` only says that the padding is kept. That is also
   visible in the step table: the only rule that changes the array is R6,
   and it swaps two positions `< N` (Lemma C). The C++ frame property is
   separate: by (H-iter), (H-ref), Lemmas W and X, (H-less.5) and Lemma H,
   no C++ step writes outside `[b, e)`. ∎

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemma C (valid dereferences in Lemma W, valid positions in Lemma X); termination |
| (H-iter) | `e-b = N` in row 3; the index arithmetic in rows 6, 9, 15, 16; the tests in rows 2, 7, 8, 10, 11; `x' = x` in the iterator rows; Lemmas W and X (by-value iterator arguments); the type of `h` (§1.3) |
| (H-ref) | Lemma W: `*i`, `*j` read `x[ι p]`, `x[ι q]` |
| (H-less.1) `less` is a function of the values | Lemma W, hence the J3 fact of Lemma C and rows 13 and 14: the C++ test is `lt(x[c], x[c-h])` |
| (H-less.2) `less` does not modify the range, and no element outside it | Lemma W, hence rows 12 and 13: `x' = x`; the frame in §5 |
| (H-less.3) strict weak order | Lemma P: the `TotalPreorder` instance needed to state `sort` (Lemma S3), and `sort_is_correct` in §5 |
| (H-less.4) `less` returns normally | Lemma W; termination in §5 |
| (H-less.5) moves of `less` keep its value and are harmless | Lemma W (`less*` computes `lt`); row 1; the frame and termination in §5 |
| (H-iter-swap) | Lemma X, hence row 14; the frame and termination in §5 |

So the step correspondence (Lemma R) between the C++ code and the machine of
§2 holds for any deterministic, side-effect-free `less`. The
strict-weak-order requirement is used twice. It makes `leb` a
`TotalPreorder`, which is needed before the machine can be identified with
`sort` at all (Lemma S3), so it is needed for "implements `sort`". Through
`sort_is_correct`, it then turns "implements `sort`" into "sorts".

Several details of the C++ code carry the correspondence:

- The test is `iter_less(j, j-h)`, that is `less(*j, *(j-h))`, "the element
  `h` positions to the left is strictly greater", which is
  `negb (leb (a (c-h)) (a c))` by (K). A non-strict test would also swap
  equivalent elements. The result would still be sorted, but it would
  arrange equivalent elements differently, so it would not be `sort`.
- `&&` evaluates `j-b >= h` first and does not call `iter_less` when it is
  false, exactly like `if i <? h then a` in `insert_before` (R8 makes no
  comparison).
- The inner loop moves its own iterator `j`, a copy of `i`, and the middle
  loop continues from `++i`. This matches `insert_before` returning to
  `h_sort a' (i+1) h len'`: `insert_before` gets its own position argument,
  and `h_sort` keeps `i`. A version whose inner loop moved `i` itself would
  break row 16: after an insertion, `p` would no longer be the position that
  `h_sort` continues from.
- The loop stops when `h /= 3` reaches 0, which is the test `0 <? h` of
  `sort_impl`. The fuel never stops the Rocq evaluation early. While
  `h ≥ 1`, the outer fuel `h₀ - k` is positive because `3^k ≤ h₀`
  (Lemma C), and the inner fuel `φ` is positive by Lemma F. R3 only fires
  when `h = 0` as well, and R9 never fires. This does not need the facts
  about Knuth gaps that `ShellProofs.v` uses for sortedness (`knuth_div3`):
  they show that the last pass has gap 1, which the refinement does not need
  to know.

The interface constraints match the calls. `Less` is constrained through
`indirect_strict_weak_order<I>`, which checks calls on `Less&` with
`iter_reference_t<I>` arguments. That is exactly the call
`std::invoke(less*, *i, *j)` on the lvalue member in the wrapper. The
constraints `std::invocable<IterLess&, I, I>` and
`std::invocable<IterSwap&, I, I>` of `shell_sort_swap_indirect` check calls
on lvalue function objects, as the code makes them, with rvalue `I`
arguments, while the code passes the lvalue `j` and the prvalue `j-h`. For
the two types that `shell_sort_swap` passes, `iter_less_from` and
`rf::iter_swap`, every `operator()` takes its iterators by value, so the
value category of the arguments does not matter, and there is no gap.

### 6.2 Step counts

The correspondence also gives exact operation counts. Every R6 or R7 step is
one `less` call, and every R6 step is one `iter_swap` call. R8 steps make no
call. Each R4 step starts one insertion, and each insertion ends with exactly
one R7 or R8 step (R9 never fires). A pass with gap `h` makes `N - h`
insertions. So, summing over the gaps `h₀, h₀/3, …, 1`:

```
#comparison = #R6 + #R7
#swap       = #R6
#R7 + #R8   = Σ_h (N - h)
```

- Best case (already sorted): the first test of every insertion is a
  comparison (`c = p ≥ h`), and it is false. So every insertion is a single
  R7 step: `Σ_h (N - h)` comparisons and no swaps. This is the best-case
  formula in the comment above `shell_sort_swap`.
- Every R8 step comes after at least one R6 step, because an insertion
  starts at `c = p ≥ h`. So `#R8 ≤ #swap`.

For example, `data/numbers_10.txt` has `N = 10`, so `h₀ = 4`, the gaps are
4 and 1, and there are `6 + 9 = 15` insertions. With counting `iter_less`
and `iter_swap`, as in `tools/sort_lab`, `shell_sort_swap_indirect` makes 23
comparisons and 12 swaps on it: `R6 = 12`, `R7 = 11` and `R8 = 4`. So 4
insertions moved their element to a position below the gap. On
`data/numbers_100.txt` (gaps 40, 13, 4, 1; 342 insertions) the counts are
692 comparisons and 389 swaps, with `R7 = 303` and `R8 = 39`.

### 6.3 The guard `if (b == e) return;`

Without the guard, `N = 0` gives `compute_h(0) = 1`, and the middle loop
starts at `i = b + 1`, which is past `e`. Forming that iterator is undefined
behaviour, and the test `i != e` would never become false. Meanwhile
`sort a 0 = a` (§1.2). With the guard, the C++ function returns at once and
writes nothing, which is all that the theorem of §5 asks for when `N = 0`.
In the proof, the guard is what gives `N ≥ 1`, and `N ≥ 1` is used only at
H0 (Lemma C): `h₀ ≤ N` makes `b+h` valid.

### 6.4 `shell_sort_swap_indirect`

Called directly, for example by `tools/sort_lab` with tracing lambdas,
`shell_sort_swap_indirect` has the same body, and §2 to §5 apply unchanged
once Lemmas W and X are replaced by hypotheses about the caller's
`iter_less` and `iter_swap`. Row 1 disappears, and the execution starts at
S0.

These hypotheses come from elsewhere. The constraints are only
`std::invocable<IterLess&, I, I>` and `std::invocable<IterSwap&, I, I>`,
which do not require equality preservation. So the content of Lemma W comes from the precondition
`iter_less(p, q) == r(*p, *q)` for a strict weak order `r`, with `lt := r`,
and the exchange part of Lemma X from the precondition "`iter_swap(p, q)`
exchanges `*p` and `*q`". The self-swap half, "`swap(p, p)` is a no-op", is
not used, because the two positions always differ by `h ≥ 1`. As above, the
frame of `iter_less` (it is given iterator copies, and may write through
them), the frame of `iter_swap`, the fact that neither changes the caller's
`j` (true for any callee, because iterators are passed by value), and the
normal returns are additional assumptions. So are the copies: the function
objects are taken by value, so a caller passing lvalues has them copied,
and copying and destroying them must return normally and modify no element.
Effects outside the sequence, such as the counters and trace output of
`sort_lab`, are allowed.

The constraints check calls on lvalue `IterLess` and `IterSwap` objects, as
the code makes them, but with rvalue `I` arguments, while the code passes
an lvalue `j` and a prvalue `j-h`. The two can only differ for a callable
overloaded on the value category of its arguments.
