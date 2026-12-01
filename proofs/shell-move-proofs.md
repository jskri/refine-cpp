Note: LLM-generated file

# Refinement proof: `shell_sort_move` implements `sort`

This document argues informally that `shell_sort_move` in
`include/refine/shell_sort.hpp` implements `sort` from
`models/sorts/Shell.v`, as the comment of `shell_sort_move_indirect`
claims: "same comparisons in the same order, only the moves differ (the
swaps of an `insert_before` are replaced by a rotation, by steps of h,
through the temporary)".

The proof combines two earlier ones:

- the Rocq side, the outer loops and the gap are those of
  `shell-proofs.md`: the instance of §1.1, the initial gap (Lemma H), the
  machine of §2 (rules R1 to R9, Lemmas S1 to S3) and the fuel lemma
  (Lemma F) are reused unchanged;
- the insertion is that of `insertion-move-proofs.md`, with stride `h`
  instead of 1: the element being inserted waits in the temporary `v`, the
  position it would occupy (the *hole*) holds a moved-from object, and the
  abstraction function puts `v` back into the hole. Every shift is then
  one swap of `insert_before` (R6).

`shell_sort_move_indirect`, which `shell_sort_move` calls, is discussed on
its own in §6.4.

## 0. The program and conventions

### 0.1 C++ (`include/refine/shell_sort.hpp`, `include/refine/functional.hpp`)

`shell_sort_move` wraps `less` into an iterator comparator and calls
`shell_sort_move_indirect` with the default movers:

```cpp
// precondition: bounded_range(b, e)
// precondition: iter_less(p, q) == r(*p, *q) and iter_less(v, q) == r(v, *q) for a strict weak order r
// precondition: iter_move(p, q) moves *q into *p (it is never called with p == q)
// precondition: iter_save(p) moves *p out and returns it
// precondition: valiter_load(p, v) moves v into *p
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires std::indirectly_movable_storable<I, I> &&
           std::invocable<IterLess&, I, I> && std::invocable<IterMove&, I, I> &&
           std::invocable<IterSave&, I> && std::invocable<ValIterLoad&, I, std::iter_value_t<I>&> &&
           std::invocable<IterLess&, std::iter_value_t<I>&, I> &&
           std::convertible_to<std::invoke_result_t<IterSave&, I>, std::iter_value_t<I>>
void shell_sort_move_indirect(I b, S e, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  if (b == e) return;
  for (auto h = rf::compute_h(e-b); h >= 1; h /= 3) {
    for (I i = b+h; i != e; ++i) {
      I k = i-h;
      if (! iter_less(i, k)) continue;
      std::iter_value_t<I> v = iter_save(i);
      I hole = i;
      do {
        iter_move(hole, k);
        hole = k;
      } while (hole-b >= h && iter_less(v, k -= h));
      valiter_load(hole, v);
    }
  }
}

// precondition: bounded_range(b, e)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::indirectly_movable_storable<I, I>
void shell_sort_move(I b, S e, Less less = {}) {
  rf::shell_sort_move_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}
```

`compute_h` is the function of `shell-proofs.md` §0.1. The function objects
(`functional.hpp`):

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

struct iter_save {
  template<std::input_iterator I>
  constexpr std::iter_value_t<I> operator()(I j) const {
    return std::ranges::iter_move(j);
  }
};

struct valiter_load {
  template<std::input_iterator I>
  constexpr void operator()(I i, std::iter_value_t<I>& v) const {
    *i = std::move(v);
  }
};
```

The document covers `shell_sort_move(b, e, less)` with an explicit `less`.
The default `less` and the range overloads follow, as in `shell-proofs.md`
§0.1. Inside `shell_sort_move_indirect`, called from `shell_sort_move`,
`iter_less` is the wrapper built by `make_iter_less`, whose member is
written `less*`, and `iter_move`, `iter_save`, `valiter_load` are
value-initialized empty objects.

### 0.2 Rocq

`swap`, `insert_before`, `h_sort`, `sort_impl`, `compute_h` and `sort` are
those of `shell-proofs.md` §0.2.

### 0.3 Notation

As in `shell-proofs.md` §0.3, with two changes and some additions:

- the C++ code names an iterator `k`, so the ghost pass counter of
  `shell-proofs.md` §3 is written `g` here;
- `c := ι(hole)` is the position of the hole, and `p := ι(i)`;
- *dead*, *live* and `x[d ↦ u]` are as in `insertion-move-proofs.md` §0.3;
- `G := h₀ - g - 1`, the fuel left to `sort_impl` during the pass with
  counter `g`.

### 0.4 Hypotheses

(H-range), (H-iter), (H-ref) are those of `shell-proofs.md` §0.4. The
others are:

- **(H-less)** `Less` models `indirect_strict_weak_order<I>`. Two call forms
  occur, on an lvalue `l` of type `Less`: `std::invoke(l, *p, *q)` for
  iterators `p`, `q` at live positions `< N`, and `std::invoke(l, w, *q)`
  for `w` a `const` lvalue of type `iter_value_t<I>` and `q` at a live
  position `< N`. Each call
  1. depends only on the values of its arguments and of `l`. For the `less`
     passed to `shell_sort_move`, write `lt(u, w)` for the function computed
     by the first form. The second form computes the same function:
     `std::invoke(l, w, *q) = lt(u, x[ι q])` when `w` holds `u`;
  2. does not modify its arguments, any other element of the range, or any
     element outside the range. Effects on other state are allowed;
  3. `lt` is a strict weak order;
  4. returns normally;
  5. moving a `Less` gives an object with the same value, and moving and
     destroying `Less` objects return normally and modify no element.
- **(H-out)** For `p` at a live position `< N`, the expression
  `std::ranges::iter_move(p)` used to copy-initialize an object of type
  `iter_value_t<I>` gives it the value `x[ι p]`, makes position `ι p` dead,
  changes no other element of the range and no element outside it, and
  returns normally.
- **(H-shift)** For `p`, `q` at different positions `< N`, `q` live,
  `*p = std::ranges::iter_move(q)` leaves the value `x[ι q]` at position
  `ι p`, which becomes live, makes position `ι q` dead, changes no other
  element, and returns normally. `p` may be dead.
- **(H-in)** For `p` at a position `< N` and an lvalue `w` of type
  `iter_value_t<I>`, `*p = std::move(w)` leaves the value of `w` at position
  `ι p`, which becomes live, changes no other element, and returns
  normally. Destroying `w` afterwards returns normally and changes no
  element.

What the signature implies, and what is assumed, is as in
`shell-proofs.md` §0.4 for (H-less) and as in `insertion-move-proofs.md`
§0.4 for the moves, with one more gap. The wrapper calls `less*` with a
`const` lvalue `iter_value_t<I> const&`, while
`indirect_strict_weak_order<I>` checks `iter_value_t<I>&`, a non-`const`
lvalue. So (H-less) for the second form is an assumption, both for its
agreement with the first form and for the `const` lvalue argument. Both are
immediate for `std::less<>`, `std::ranges::less`, or a comparator taking
`T const&` parameters. A `Less` that cannot be called with a `const` value
makes the wrapper ill-formed, and the code does not compile.

### 0.5 The function objects

> **Lemma W (`iter_less`).** Inside `shell_sort_move_indirect`, called
> from `shell_sort_move`:
> 1. for `p`, `q` at live positions `< N`, `iter_less(p, q)` returns
>    `lt(x[ι p], x[ι q])`;
> 2. for the lvalue `v` holding `u`, and `q` at a live position `< N`,
>    `iter_less(v, q)` returns `lt(u, x[ι q])`.
>
> In both cases the call changes no element, leaves the caller's iterators
> and `v` unchanged, and returns normally.

*Proof.* Part 1 is Lemma W of `shell-proofs.md` §0.5, unchanged: the call
`iter_less(i, k)` has two lvalue arguments of type `I`, and the template
`operator()(I1, I2)` is selected, as there. For part
2, the arguments are an lvalue of type `iter_value_t<I>` and an lvalue of
type `I` (`k -= h` is an lvalue). The non-template `operator()` takes
`iter_value_t<I> const&` and `I`, which is an exact match: a direct
reference binding and a copy. The template `operator()(I1, I2)` is only
viable if `iter_value_t<I>` models `input_iterator`, as when sorting
iterators. It is then an exact match too, with two copies. The conversion
sequences are indistinguishable ([over.ics.rank]: the lvalue-to-rvalue
conversion of a copy is an lvalue transformation, and the tie-breaks
between reference bindings need two reference bindings), so the
non-template is preferred ([over.match.best]). So the call is `std::invoke(less*, v, *j)` with
`v` as a `const` lvalue and `*j` of type `iter_reference_t<I>`, which by
(H-less.1) and the moves of (H-less.5) (as in `shell-proofs.md`) returns
`lt(u, x[ι q])`. The rest is (H-less.2) and (H-less.4), and `v` is passed
by `const` reference, so it is unchanged. ∎

If the template were selected for an `iter_value_t<I>` that is an
iterator, it would dereference `v`, so the tie-break matters.

> **Lemma V (the movers).** Inside `shell_sort_move_indirect`, called from
> `shell_sort_move`:
> 1. for `p`, `q` at different positions `< N`, `q` live,
>    `iter_move(p, q)` has the effect of (H-shift);
> 2. for `p` at a live position `< N`,
>    `std::iter_value_t<I> v = iter_save(p);` has the effect of (H-out) on
>    `v` and the range;
> 3. for `p` at a position `< N`, `valiter_load(p, v)` has the effect of
>    (H-in) on the range, and leaves `v` unspecified.
>
> None of them changes the caller's iterators, and all return normally.

*Proof.*
1. `rf::iter_move::operator()` is constrained by `indirectly_movable<I, I>`,
   which `indirectly_movable_storable<I, I>` includes. It evaluates
   `*i = std::ranges::iter_move(j)` on copies of `p` and `q`, which is
   (H-shift).
2. `rf::iter_save::operator()` returns `std::ranges::iter_move(j)` as a
   prvalue of type `iter_value_t<I>`: the return object is copy-initialized
   from it, which is (H-out). The prvalue then initializes `v`, which is a
   guaranteed copy elision.
3. `rf::valiter_load::operator()` takes `v` by lvalue reference and
   evaluates `*i = std::move(v)` on a copy of `p`, which is (H-in).

The three classes are empty, so constructing, moving and destroying them
touches no element. ∎

## 1. Instantiating the Rocq parameters

`A`, `leb`, Lemma P, the identity (K), the case `N = 0`, `pad`, `â`, `a₀`,
`h₀` and Lemma H are those of `shell-proofs.md` §1. (K) reads
`lt(x[c], x[c-h]) = negb (leb (x[c-h]) (x[c]))`. It is used below with the
value of `v` in place of `x[c]`.

For `N = 0`, `shell_sort_move` builds the wrapper, enters
`shell_sort_move_indirect`, finds `b == e`, and returns without reading or
writing any element, as in `shell-proofs.md` §1.2. From here on `N ≥ 1`.

## 2. Rocq small-step semantics

The machine of `shell-proofs.md` §2 is reused unchanged. Recall:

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

with `t(a, c, h) = negb (leb (a (c-h)) (a c))`. The machine is
deterministic, and `Pass(a₀, h₀, h₀) →* Done(sort a₀ N)` (Corollary to
Lemma S3).

## 3. C++ small-step semantics

As in `shell-proofs.md` §3, `compute_h` is one step, and the function
objects are covered by Lemmas W and V. A C++ state is a program point
together with `x`, the value of `v` when it is initialized, the variable
`h`, the ghost pass counter `g`, and the indices `ι(i)`, `ι(k)`, `ι(hole)`
of the live iterators.

| point | about to execute |
|---|---|
| W0 | `rf::make_iter_less<I>(std::move(less))` and the call to `shell_sort_move_indirect` |
| S0 | test `b == e` |
| S1 | `auto h = rf::compute_h(e-b)`, and the ghost update `g := 0` |
| S2 | outer test `h >= 1` |
| H0 | `I i = b+h` |
| H1 | middle test `i != e` |
| J0 | `I k = i-h` |
| J1 | condition `iter_less(i, k)` |
| J2 | `std::iter_value_t<I> v = iter_save(i)` |
| J3 | `I hole = i` |
| J4 | `iter_move(hole, k)` |
| J5 | `hole = k` |
| J6 | `hole-b >= h`, the left operand of `&&` |
| J7 | `iter_less(v, k -= h)`, the right operand of `&&` (subtract, then call) |
| J8 | `valiter_load(hole, v)`, then the destruction of `v`, `hole` and `k` at the end of the body |
| H2 | `++i` |
| S3 | `h /= 3`, and the ghost update `g := g + 1` |
| S4 | return from `shell_sort_move_indirect` and `shell_sort_move` |

The control flow is:

- W0 → S0; S0 → S4 if `b == e`, else S0 → S1; S1 → S2;
- S2 → H0 if `h >= 1`, else S2 → S4; H0 → H1;
- H1 → J0 if `i != e`, else H1 → S3; J0 → J1;
- J1 → J2 if `iter_less(i, k)`, else J1 → H2 (`continue`, which destroys
  `k`);
- J2 → J3 → J4 → J5 → J6;
- J6 → J7 if `hole-b >= h`, else J6 → J8 (`&&` does not call `iter_less`);
- J7 → J4 if `iter_less(v, k -= h)`, else J7 → J8;
- J8 → H2 → H1; S3 → S2.

> **Lemma C (C++ invariant).** If `N ≥ 1`, then in every reachable state:
> - S2: `h = h₀ / 3^g`, so `0 ≤ h ≤ h₀ ≤ N`.
> - H0 to H2, S3, and every J point: `1 ≤ h = h₀ / 3^g ≤ N` and `g < h₀`.
> - H1: `h ≤ p ≤ N`. H2 and every J point: `h ≤ p < N`.
> - J1, J2: `ι(k) = p - h`. J2: `lt(x[p], x[p-h])`.
> - J3: `ι(k) = p - h`, `v` holds the value `u` that was `x[p]` at J2, and
>   `lt(u, x[p-h])`.
> - J4: `h ≤ c ≤ p`, `ι(k) = c - h`, and `lt(v, x[c-h])`.
> - J5: `h ≤ c ≤ p` and `ι(k) = c - h`.
> - J6, J8: `0 ≤ c ≤ p - h`. J6: `ι(k) = c`.
> - J7: `h ≤ c ≤ p - h` and `ι(k) = c`.
> - **Dead positions:** exactly `p` at J3; exactly `c` at J4, J6, J7 and
>   J8; exactly `ι(k)` at J5; none at the other points.
>
> In particular `b+h` at H0, `i-h` at J0 and `k -= h` at J7 stay in
> `[b, e]`, Lemma W applies at J1 and J7, Lemma V at J2, J4 and J8, the
> move at J4 is between the distinct positions `c - h` and `c` with a live
> source, and every integer lies in `0..N+1`.

*Proof.* The facts about `h` and `g` are those of Lemma C of
`shell-proofs.md`, with `g` for its `k`: the steps of the outer and middle
loops (S0 to H2, S3) are the same. The insertion is checked as in Lemma C
of `insertion-move-proofs.md`, with stride `h`:

- J0 → J1: `p ≥ h`, so `i-h` is valid and `ι(k) = p - h`.
- J1 → J2: by Lemma W.1 the condition is `lt(x[p], x[p-h])`, and `x` is
  unchanged.
- J2 → J3: by Lemma V.2 and (H-out), `v` holds `u = x[p]` and `p` is dead.
- J3 → J4: `c = p`, so `ι(k) = c - h` and `lt(v, x[c-h])`.
- J4 → J5: `c` is dead, and `c - h` is live and different because `h ≥ 1`.
  By Lemma V.1, `c` becomes live and `c - h = ι(k)` dead.
- J5 → J6: `c' = ι(k) = c - h`, so `0 ≤ c' ≤ p - h`, `ι(k) = c'`, and the
  dead position is `c'`.
- J6 → J7: `hole-b` is `c` (H-iter), and the test gives `c ≥ h`.
- J7 → J4: `k -= h` gives `ι(k) = c - h ≥ 0`. The condition was true, so by
  Lemma W.2 `lt(v, x[c-h])`, and `x` is unchanged. `c ≤ p - h < p`.
- J6 → J8, J7 → J8: `c` is unchanged.
- J8 → H2: by Lemma V.3, position `c` becomes live.
- J1 → H2: nothing has been moved. ∎

## 4. Abstraction function and step correspondence

### 4.1 The abstraction function α

Write `φ(d) := p + 1 - (p - d)/h`, the fuel of `insert_before` when the
element being inserted is at position `d`, as in `shell-proofs.md` §4.1.

| point | α(state) |
|---|---|
| W0, S0, S1 | `Pass(â(x), h₀, h₀)` |
| S2, H0 | `Pass(â(x), h, h₀ - g)` |
| H1, J0 | `HS(â(x), h, G, p, N - p)` |
| J1, J2 | `IB(â(x), h, G, p, N - p, p, φ(p))` |
| J3 | `IB(â(x[p ↦ v]), h, G, p, N - p, p, φ(p))` |
| J4, J6, J7 | `IB(â(x[c ↦ v]), h, G, p, N - p, c, φ(c))` |
| J5 | `IB(â(x[ι k ↦ v]), h, G, p, N - p, ι k, φ(ι k))` |
| J8 | `HS(â(x[c ↦ v]), h, G, p + 1, N - p - 1)` |
| H2 | `HS(â(x), h, G, p + 1, N - p - 1)` |
| S3 | `Pass(â(x), h/3, G)` |
| S4 | `Done(â(x))` |

By Lemma C, the position replaced by `v` is exactly the dead position at
J3 to J8, so α reads only live values. J5, J8, H2 and S3 are one statement
behind the machine, and α shows the configuration after that statement, as
at J4, H2 and S3 in `shell-proofs.md`.

Lemma F of `shell-proofs.md` §4.1 applies with `g` for `k`:
`h₀ - g = S G`, `φ(p) = p + 1`, `φ(d) ≥ d + 1 ≥ 1` for `d ≤ p`, and
`φ(d - h) = φ(d) - 1` for `h ≤ d ≤ p`.

### 4.2 Step table

| # | C++ step | Rocq | check |
|---|---|---|---|
| 1 | W0 → S0: build the wrapper, call | stutter | moves of `less` and copies of empty objects leave `x` unchanged (H-less.5) |
| 2 | S0 → S1: `b == e` is false | stutter | test only |
| 3 | S1 → S2: `h = compute_h(e-b)`, `g := 0` | stutter | `h = h₀` (Lemma H) |
| 4 | S2 → H0: `h >= 1` is true | stutter | test only |
| 5 | S2 → S4: `h >= 1` is false | **R2** or **R3** | as row 5 of `shell-proofs.md` |
| 6 | H0 → H1: `I i = b+h` | **R1** | as row 6 of `shell-proofs.md` |
| 7 | H1 → J0: `i != e` is true | stutter | test only; gives `p < N` |
| 8 | H1 → S3: `i != e` is false | **R5** | as row 8 of `shell-proofs.md` |
| 9 | J0 → J1: `I k = i-h` | **R4** | see below |
| 10 | J1 → J2: `iter_less(i, k)` is true | stutter | `x' = x` (Lemma W.1) |
| 11 | J1 → H2: `iter_less(i, k)` is false | **R7** | see below |
| 12 | J2 → J3: `v = iter_save(i)` | stutter | `x'[p ↦ v] = x` (Lemma V.2) |
| 13 | J3 → J4: `I hole = i` | stutter | `c = p` |
| 14 | J4 → J5: `iter_move(hole, k)` | **R6** | see below |
| 15 | J5 → J6: `hole = k` | stutter | `c' = ι k` |
| 16 | J6 → J7: `hole-b >= h` is true | stutter | test only; gives `c ≥ h` |
| 17 | J6 → J8: `hole-b >= h` is false | **R8** | see below |
| 18 | J7 → J4: `iter_less(v, k -= h)` is true | stutter | `c` unchanged, `x' = x` (Lemma W.2) |
| 19 | J7 → J8: `iter_less(v, k -= h)` is false | **R7** | see below |
| 20 | J8 → H2: `valiter_load(hole, v)` | stutter | `x' = x[c ↦ v]` (Lemma V.3) |
| 21 | H2 → H1: `++i` | stutter | `p' = p + 1` |
| 22 | S3 → S2: `h /= 3`, `g := g + 1` | stutter | `α(S2) = Pass(â, h/3, h₀ - (g + 1)) = α(S3)` |

The step S0 → S4 is not reachable when `N ≥ 1`.

**Row 9 (R4).** `α(J0) = HS(â, h, G, p, N - p)` with `p < N`, so R4 gives
`IB(â, h, G, p, N - p, p, p + 1)`. Only `k` changes, and `φ(p) = p + 1`
(Lemma F), so this is `α(J1)`. Unlike `shell_sort_swap`, R4 is the
creation of `k`, not of `j`; the configuration is the same.

**Row 11 (R7).** `α(J1) = IB(â(x), h, G, p, S (N - p - 1), p, φ(p))` with
`φ(p)` a successor and `p ≥ h` (Lemma C). By Lemma W.1 the C++ condition is
`lt(x[p], x[p-h])`, which is `t(â(x), p, h)` by (K). It is false, so R7
applies and gives `HS(â(x), h, G, p + 1, N - p - 1)`, which is `α(H2)`.
Nothing has been moved: "an element already in place is not moved".

There is no C++ test `hole-b >= h` before this comparison. It is not
needed: the insertion starts at `c = p ≥ h`, so the model's test `c <? h`
is false at that step, and it is part of the R7 (or R6) step, not a step of
its own.

**Row 14 (R6).** Let `z := x[c ↦ v]`. By Lemma C at J4, `h ≤ c ≤ p < N`,
`ι k = c - h` and `lt(v, x[c-h])`. Since `z[c] = v` and `z[c-h] = x[c-h]`,
(K) gives `t(â(z), c, h) = true`. With `φ(c) = S (φ(c) - 1)` (Lemma F), R6
applies to `α(J4) = IB(â(z), h, G, p, N - p, c, φ(c))` and gives
`IB(swap (â(z)) c (c-h), h, G, p, N - p, c - h, φ(c) - 1)`. After the step,
by Lemma V.1, `x'[c] = x[c-h]`, `c - h` is dead, and `x'[k'] = x[k']`
elsewhere, so
`α(J5) = IB(â(x'[c-h ↦ v]), h, G, p, N - p, c - h, φ(c - h))`. By
Lemma F, `φ(c - h) = φ(c) - 1`. And `x'[c-h ↦ v] = swap z c (c-h)` on
`0..N`: at `c` both give `x[c-h] = z[c-h]`; at `c - h` both give `v = z[c]`;
elsewhere both give `x[k'] = z[k']`. Beyond `N` both are `pad`.

**Row 17 (R8).** The test is false, so `c < h`. `α(J6) = IB(â(z), h, G, p,
S (N - p - 1), c, φ(c))` with `φ(c)` a successor (Lemma F), so R8 gives
`HS(â(z), h, G, p + 1, N - p - 1)`, which is `α(J8)`.

**Row 19 (R7).** At J7, `h ≤ c` and `ι k = c` (Lemma C). The step sets
`ι k = c - h`, then by Lemma W.2 returns `lt(v, x[c-h])`, which is
`t(â(z), c, h)` by (K). It is false, so R7 applies to
`α(J7) = IB(â(z), h, G, p, S (N - p - 1), c, φ(c))` and gives
`HS(â(z), h, G, p + 1, N - p - 1)`, which is `α(J8)`, since `x' = x`.

**Rows 12 and 20.** By Lemma V.2, after row 12 `v` holds `x[p]` and only
`p` changed, so `â(x'[p ↦ v]) = â(x)`. By Lemma V.3, after row 20
`x' = x[c ↦ v]`, so `α(H2) = HS(â(x'), …) = α(J8)`.

> **Lemma R (refinement).** Assume `N ≥ 1`. If `σ → σ'` is a C++ step
> between reachable states, then either `α(σ') = α(σ)`, or `α(σ) → α(σ')`
> is exactly one of R1 to R8.

*Proof.* The rows cover every step allowed by the control flow of §3,
except S0 → S4, which is not reachable when `N ≥ 1`. ∎

## 5. Main theorem

> **Theorem.** Assume (H-range), (H-iter), (H-ref), (H-less), (H-out),
> (H-shift) and (H-in). Then `shell_sort_move(b, e, less)` terminates. If
> `N ≥ 1`, `x_f[k] = sort a₀ N k` for every `k < N`, and the `less` calls
> are, in order and with the same results, the comparisons of the R6 and
> R7 steps of the run of §2. Consequently, for every `N`:
> 1. **sorted:** for all `i ≤ j < N`, `¬lt(x_f[j], x_f[i])`;
> 2. **permutation:** there is an injective `p : 0..N → 0..N` with
>    `x₀[k] = x_f[p k]` for all `k < N`;
> 3. **frame:** no element outside `[b, e)` is modified, and on return every
>    position of `[b, e)` is live.

*Proof.* As in `shell-proofs.md` §5, with these changes.

- *Comparisons.* The steps that call `less` are rows 10, 11, 18 and 19.
  Rows 11 and 19 are R7 steps. Rows 10 and 18 are each followed, after
  stutters only (rows 12 and 13 for row 10), by row 14, an R6 step, whose
  side condition is the result of the call. Every R6 step is row 14, which
  is reached from J3 or from J7, that is after row 10 or row 18. So the
  calls correspond one to one, in order, to the R6 and R7 steps.
- *Termination.* The stutter steps form no cycle, and there are at most 4
  consecutive ones: the chains are W0 → S0 → S1 → S2 → H0,
  J1 → J2 → J3 → J4, J5 → J6 → J7 → J4, J8 → H2 → H1 → J0 and
  S3 → S2 → H0. Every state other than S4 has an enabled step that
  completes, by Lemma C, Lemma H, Lemmas W and V and (H-less.5). So the
  execution ends at S4, the only point whose image is `Done`, and no
  position is dead there.
- *Correctness and frame.* Lemma P and `sort_is_correct` from
  `ShellProofs.v`, as in `shell-proofs.md` §5. ∎

So `shell_sort_move` and `shell_sort_swap` are two refinements of the same
machine run, with the same `less` calls on the same values and with the
same results. In `shell_sort_move`, the first argument of a call is the
temporary `v`, except for the first comparison of each insertion.

## 6. Remarks

### 6.1 Where each hypothesis is used

| hypothesis | used in |
|---|---|
| (H-range) | Lemma C (valid positions); termination |
| (H-iter) | the index arithmetic and tests of Lemma C; the stutter rows; `e-b = N` in row 3 |
| (H-ref) | Lemma W: `*i`, `*j` read the values at the positions |
| (H-less.1), both call forms | Lemma W, hence rows 11 and 19 and the R6 side condition of row 14 |
| (H-less.2) | Lemma W, hence rows 10, 11, 18, 19: `x' = x`; the frame |
| (H-less.3) | Lemma P: the `TotalPreorder` instance needed to state `sort`, and `sort_is_correct` |
| (H-less.4), (H-less.5) | Lemma W; row 1; termination |
| (H-out) | Lemma V.2, hence row 12 and the dead position at J3 |
| (H-shift) | Lemma V.1, hence row 14 and the dead position at J5 |
| (H-in) | Lemma V.3, hence row 20; no position dead on return |

### 6.2 Details of the code that carry the correspondence

The details of `shell-proofs.md` §6.1 about the gaps carry over: the inner
loop moves its own iterators, the middle loop continues from `++i`, and the
loop ends when `h /= 3` reaches 0, with the fuels never running out
(Lemma F; R9 never fires). Those of `insertion-move-proofs.md` §6.2 carry
over to the insertion, with stride `h`:

- the first comparison is made in place, before the save, so an element
  already in place is not moved (row 11);
- the hole is the position `c` of the model, and a shift by `h` is the swap
  `swap a c (c-h)` of R6, seen through α;
- `hole-b >= h` is tested before `iter_less`, and `&&` skips the comparison
  when it is false. This is `if i <? h then a` in `insert_before` (R8),
  which makes no comparison either. `k` is only decremented by `h` inside
  the right operand, so it never goes before `b`;
- the test is strict, so equivalent elements are not shifted.

### 6.3 Counts

As in `shell-proofs.md` §6.2, every R6 or R7 step is one `less` call, so
`shell_sort_move` makes exactly the comparisons of `shell_sort_swap`. Every
R6 step is one shift (row 14), and every insertion whose first test is true
makes one save and one load. So

```
#comparison = #R6 + #R7       (as shell_sort_swap)
#move       = #R6 + 2K        (K = number of insertions whose first test is true)
```

where `#R6` is the number of swaps of `shell_sort_swap`. A swap typically
being 3 moves, `shell_sort_swap` moves elements `3·#R6` times.

For example, on `data/numbers_10.txt`, `shell_sort_move_indirect` with
counting operations, as in `tools/sort_lab`, makes 23 comparisons and 26
moves: `#R6 = 12` shifts, the 12 swaps of `shell_sort_swap`, and `K = 7`. On
`data/numbers_100.txt` it makes 692 comparisons and `771 = 389 + 2·191`
moves. A literal Python transcription of `insert_before`, `h_sort`,
`sort_impl`, `compute_h` and `sort` gives the comparison trace of
`shell_sort_move_indirect`, position by position (the first position being
the temporary after the first comparison of each insertion), and its final
contents. They were compared on random inputs of every length from 0 to 69
(with and without duplicates), on sorted, reversed and constant inputs, and
on `data/numbers_10.txt`, `numbers_100.txt` and `numbers_1000.txt`. No move
had equal source and target, and the transcription never ran out of fuel.

### 6.4 `shell_sort_move_indirect`

Called directly, for example by `tools/sort_lab` with tracing lambdas,
`shell_sort_move_indirect` has the same body, and §2 to §5 apply unchanged
once Lemmas W and V are replaced by hypotheses about the caller's
operations. Row 1 disappears, and the execution starts at S0. The
hypotheses come from the precondition comments:

- Lemma W comes from "`iter_less(p, q) == r(*p, *q)` and
  `iter_less(v, q) == r(v, *q)` for a strict weak order `r`", with
  `lt := r`. The agreement of the two call forms is stated by the
  precondition here;
- Lemma V.1 comes from "`iter_move(p, q)` moves `*q` into `*p`". "It is
  never called with `p == q`" is a guarantee, which Lemma C proves: the
  positions are `c` and `c - h` with `h ≥ 1`;
- Lemma V.2 comes from "`iter_save(p)` moves `*p` out and returns it",
  with `v` copy-initialized from the result, which the `convertible_to`
  constraint allows;
- Lemma V.3 comes from "`valiter_load(p, v)` moves `v` into `*p`".

As in `shell-proofs.md` §6.4, the frames, the normal returns, and copying
and destroying the function objects without touching an element are
additional assumptions. The constraints check calls on lvalue function
objects, as the code makes them, but with rvalue `I` arguments, while the
code passes lvalues (`i`, `k`, `hole`, and `k -= h` at J7). They can only
differ for a callable overloaded on the value category of its arguments.

### 6.5 The guard `if (b == e) return;`

As in `shell-proofs.md` §6.3: without it, `N = 0` would give
`compute_h(0) = 1` and `i = b + 1`, past `e`.
