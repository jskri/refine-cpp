# Informal proofs of the `sllist` invariants

This document argues informally that every state invariant and every step
invariant (temporal property) declared in `main.tla` holds for all behaviors
of `Spec`. The `CompareThreeWay*` theorems are constant-level facts about
`CompareThreeWay`, not state or step invariants, so this document does not
cover them.

## 0. Notation and conventions

- `L` is `_LenL(l)` and `L'` is `_LenL(l')`.
- `N` is `Len(seqVals)` for the range actions.
- For `Steal(src)` and `Assign(src)`, `L1` is `L` and `L2` is `_LenL(src)`.
- For `SpliceAfter(addr, src, begin, end)`, `b` is `_IndexOf(src, begin)`,
  `e` is `_IndexOf(src, end)` and `D` is `e-b-1`.
- For an address argument `addr`, `j` is `_IndexOf(l, addr)`. For
  `EraseRangeAfter`, `b` is `_IndexOf(l, begin)` and `e` is `_IndexOf(l, end)`.
- "Node `k`" means `l[k]`.
- `a..b` is the integer interval, empty when `b < a`. `Cardinality(0..n) = n+1`
  for `n >= -1`.

`CHOOSE` matters here. `CHOOSE x \in S : P(x)` is a member of `S` satisfying
`P` only if such a member exists. Otherwise it is an unspecified value. So each
use of `_NewAddr`, `_NewAddrs` and `_IndexOf` needs a witness, and the
invariant has to supply it.

## 1. The inductive invariant

`TypeOK` is not inductive on its own. For example, it allows `l = <<[addr |-> a, val |-> x]>>` (indexed from 0) with
`a /= NullAddr`. In that state `EraseAfter(a)` has `j = 0 /= L-1 = -1`, so it
builds `l'` with domain `0..-1 = {}`, which is not in `List`.

The inductive invariant is the spec's `CorrectState`, written `Inv` below:

```
Inv == CorrectState == TypeOK /\ WellFormed(l)

WellFormed(l_) ==
   /\ l_[_LenL(l_)] = _EndNode                                   \* (W1)
   /\ \A i \in 0.._LenL(l_)-1 : l_[i].addr /= NullAddr            \* (W2)
   /\ \A i, j \in DOMAIN l_ : l_[i].addr = l_[j].addr => i = j     \* (W3)
```

(W1) says the end node is exactly `_EndNode`. In particular its address is
`NullAddr`. The value part of (W1) is needed only for `NewNodesFresh` (§4.3).
(W3) says addresses are unique.

`WellFormed` takes a list parameter because `Steal(src)` and `Assign(src)`
also require `WellFormed(src)` of their argument.

### 1.1 Basic consequences of `Inv`

Assume `Inv`. Then:

- **(C1) Shape.** `DOMAIN l = 0..L` with `L \in Nat`, and every `l[k]` is in
  `Node`. This comes from `l \in List`: `DOMAIN l = 0..n-1` with `n >= 1`, so
  `L = Cardinality(0..n-1) - 1 = n-1`.
- **(C2) Null address exactly at the end.** `l[k].addr = NullAddr <=> k = L`.
  This is (W1), since `_EndNode.addr = NullAddr`, together with (W2).
- **(C3) Addresses.** `_Addrs(l)` is finite, because it is the image of the
  finite set `0..L`. It is a subset of `Addr`, because nodes are in `Node`. It
  contains `NullAddr` by (C2).
- **(C4) `_IndexOf` is exact.** For `a \in _Addrs(l)`, some `k \in 0..L` has
  `l[k].addr = a`, so the `CHOOSE` has a witness. By (W3) that `k` is
  unique, so `_IndexOf(l, a)` is the only index whose address is `a`. In
  particular `_IndexOf(l, l[k].addr) = k` and `_IndexOf(l, NullAddr) = L`.
- **(C5) Non-end anchors.** If `a \in _Addrs(l)` and `a /= NullAddr`, then
  `_IndexOf(l, a) < L`. This follows from (C2) and (C4).
- **(C6) Fresh address.** If `_Addrs(l) /= Addr`, then some `x` is in
  `Addr \ _Addrs(l)` by (C3). That `x` is not `NullAddr`, because
  `NullAddr \in _Addrs(l)`. So `_NewAddr(l) \in Addr` and
  `_NewAddr(l) \notin _Addrs(l) \union {NullAddr}`.
- **(C7) Fresh address sequences.** Let `S` be a finite set with
  `NullAddr \in S \subseteq Addr`, and suppose
  `Cardinality(Addr) - Cardinality(S) >= N` with `N \in Nat`. Then
  `_NewAddrsSet(S, N)` is an injective function in `[1..N -> Addr]` whose
  range misses `S \union {NullAddr} = S`. Its witness comes from the set of
  free addresses `F == Addr \ S`, which excludes `NullAddr`.
  - If `Addr` is finite, then `Cardinality(F) = Cardinality(Addr) - Cardinality(S) >= N`,
    because `S \subseteq Addr`. Any `N` distinct elements of `F`,
    listed in some order, form a witness.
  - If `Addr` is infinite, then `F` is infinite, because `S` is
    finite, so a witness exists anyway. (The spec does not assume `Addr` is
    finite. In that case `Cardinality(Addr)` is unspecified, so we cannot tell
    whether the guard ever holds. Safety is unaffected: whenever the action
    does occur, the witness exists.)

  `_NewAddrs(l, N)` is `_NewAddrsSet(_Addrs(l), N)`, and `S = _Addrs(l)`
  meets the requirements by (C3). `Assign` uses
  `S = _Addrs(l) \union _Addrs(src)`, which meets them by (C3) and (C8).

  When `N = 0`, `[1..0 -> Addr] = {<<>>}`, so `_NewAddrs(l, 0) = <<>>`. When
  `N > 0`, the domain is non-empty, so `_NewAddrs(l, N) /= <<>>` and
  `_Last(_NewAddrs(l, N)) = _NewAddrs(l, N)[N]`.
- **(C8) Well-formed arguments.** (C1), (C2) and (C3) use only
  `l \in List` and `WellFormed(l)`. So they also hold for any `src \in List`
  with `WellFormed(src)`, which is the guard of `Steal`, `Assign` and
  `SpliceAfter`. So does (C4), with `src` in place of `l`.

### 1.2 The relinking lemma

Every action except `Clear`, `Steal`, `Assign` and `SetValue` builds `l'`
the same way. It keeps a subset of the old nodes, possibly reordered, and
possibly adds fresh nodes. One lemma covers all of them.

> **Lemma R (relinking).** Assume `Inv`. Suppose there are `K \in Nat`, a set
> `Fr \subseteq 0..K` of "fresh" positions with `K \notin Fr`, and a map
> `σ : (0..K \ Fr) -> 0..L` such that:
>
> 1. `DOMAIN l' = 0..K`;
> 2. `σ` is injective and `σ(K) = L`;
> 3. `l'[i] = l[σ(i)]` for every `i \in 0..K \ Fr`;
> 4. for `i \in Fr`, `l'[i] \in Node`, `l'[i].addr \notin _Addrs(l)`, and the
>    addresses `l'[i].addr` (`i \in Fr`) are pairwise distinct.
>
> Then `l' \in List` and `WellFormed(l')` hold, and `L' = K`. Also:
> - (R-a) every node of `l'` that is not a node of `l` sits at a fresh
>   position, so its address is not in `_Addrs(l)`;
> - (R-b) if `Fr = {}`, every node of `l'` is a node of `l`;
> - (R-c) if `σ` is onto `0..L`, every node of `l` is a node of `l'`.

*Proof.*
- `l' \in List`: the domain is `0..K` with `K+1 \in Nat \ {0}`. Old nodes are
  in `Node` by (C1), and fresh nodes are in `Node` by hypothesis 4. Then
  `L' = Cardinality(0..K) - 1 = K`.
- (W1) for `l'`: `l'[K] = l[σ(K)] = l[L] = _EndNode`.
- (W2) for `l'`: take `i < K`. If `i \in Fr`, then
  `l'[i].addr \notin _Addrs(l)`, which contains `NullAddr`. Otherwise
  `σ(i) /= σ(K) = L` by injectivity, so `l'[i].addr = l[σ(i)].addr /= NullAddr`
  by (C2).
- (W3) for `l'`: take `i /= k` with equal addresses. They cannot both be old,
  because `σ(i) /= σ(k)` and (W3) holds for `l`. They cannot be one old and
  one fresh, because a fresh address is not in `_Addrs(l)`. They cannot both
  be fresh, because fresh addresses are pairwise distinct by hypothesis.
- (R-a), (R-b) and (R-c) follow directly from hypothesis 3 and hypothesis 4. ∎

## 2. `Inv` is an inductive invariant

### 2.1 `Init => Inv`

`l = [i \in 0..0 |-> _EndNode]`. `_EndNode \in Node` because
`NullAddr \in Addr` and `Value /= {}` (`Axioms`), so the
`CHOOSE v \in Value : TRUE` lands in `Value`. Hence `l \in List` and `L = 0`.
`result = None` is allowed by `TypeOK`. `WellFormed(l)` holds: (W1) by
construction, (W2) because `0..-1` is empty, and (W3) because there is only
one node.

### 2.2 `Inv /\ [Next]_vars => Inv'`

A stuttering step leaves `l` and `result` unchanged, so it preserves `Inv`.
For each action below, we give the data for Lemma R and then check
`result' \in Addr \union Value \union {None}`, the only part of `Inv'` that
Lemma R does not cover. In every case, checking the `IF` branches of the
action's definition shows that `l'[i] = l[σ(i)]` on the non-fresh positions.

| Action | Precondition facts | `K` | `Fr` | `σ(i)` | σ onto? |
|---|---|---|---|---|---|
| `PushFront(v)` | (C6) | `L+1` | `{0}` | `i-1` | yes |
| `InsertAfter(addr, v)` | (C4), (C5): `j < L`; (C6) | `L+1` | `{j+1}` | `i` if `i <= j`, else `i-1` | yes |
| `InsertRangeAfter(addr, s)` | (C4), (C5): `j < L`; (C7) | `L+N` | `j+1..j+N` | `i` if `i <= j`, else `i-N` | yes |
| `PushRangeFront(s)` | (C7) | `L+N` | `0..N-1` | `i-N` | yes |
| `EraseAfter(addr)`, `j < L-1` | (C4), (C5) | `L-1` | `{}` | `i` if `i <= j`, else `i+1` | no |
| `EraseRangeAfter(begin, end)` | (C4), `b < e <= L` | `L-(e-b-1)` | `{}` | `i` if `i <= b`, else `i+(e-b-1)` | no |
| `PopFront`, `L > 0` | — | `L-1` | `{}` | `i+1` | no |
| `Reverse` | — | `L` | `{}` | `L-1-i` if `i < L`, else `L` | yes |
| `SpliceAfter(addr, src, begin, end)` | (C4), (C5): `j < L`; (C8): `b < e <= L2` | `L+D` | `j+1..j+D` | `i` if `i <= j`, else `i-D` | yes |

Checks of the side conditions of Lemma R:

- **`σ(K) = L`.** `PushFront`: `K = L+1 /= 0`, so `σ(K) = L`.
  `InsertAfter`: `j < L` gives `K = L+1 >= j+2`, so `σ(K) = L`.
  `InsertRangeAfter`: `j < L` gives `K = L+N > j+N`, so `σ(K) = L`.
  `PushRangeFront`: `K = L+N >= N`, so `σ(K) = L`.
  `EraseAfter`: `K = L-1 > j`, so `σ(K) = L`.
  `EraseRangeAfter`: `K = (L-e)+b+1 > b`, so `σ(K) = K+(e-b-1) = L`.
  `SpliceAfter`: `j < L` gives `K = L+D > j+D`, so `σ(K) = L`.
  `PopFront` and `Reverse`: immediate.
- **`K \in Nat`.** Every `K` is at least `0`. `EraseAfter` has `L-1 > j >= 0`.
  `EraseRangeAfter` has `K >= b+1`. `PopFront` has `L > 0`.
- **`σ` maps into `0..L` and is injective.** In every row, `σ` is either
  strictly increasing on its domain or the bijection of `Reverse`. Its values
  stay in range. For example, in `EraseRangeAfter`, `i <= K` gives
  `i+(e-b-1) <= L`, and in `EraseAfter`, `i <= L-1` gives `i+1 <= L`.
- **Fresh nodes.** `PushFront` and `InsertAfter` add
  `[addr |-> _NewAddr(l), val |-> v]` with `v \in Value`. By (C6) its address
  is in `Addr` and outside `_Addrs(l)`. The range actions add
  `[addr |-> newAddrs[k], val |-> seqVals[k]]` for `k \in 1..N`, with
  `seqVals \in Seq(Value)`. By (C7) these addresses are in `Addr`, pairwise
  distinct and outside `_Addrs(l)`.
- **Spliced nodes.** `SpliceAfter` puts `src[i-j+b]` at fresh position `i`,
  that is `src[k]` for `k \in b+1..e-1`. These are in `Node` by (C1) for
  `src`. Since `k < e <= L2`, `src[k].addr /= NullAddr` by (C8), and it is in
  `_Addrs(src)`, so the guard `_Addrs(src) \intersect _Addrs(l) = {NullAddr}`
  puts it outside `_Addrs(l)`. They are pairwise distinct by (W3) for `src`.
  Spliced nodes are not new nodes, but they are new to `l`, which is all
  Lemma R needs.
- **`EraseRangeAfter` guard.** By (C4) both `b` and `e` lie in `0..L`, and
  the guard gives `b < e`. Hence `e-b-1 >= 0`. Also `begin /= NullAddr`,
  since otherwise `b = L` and no `e > L` exists.

**The remaining degenerate cases.**
- `EraseAfter` with `j = L-1`, and `PopFront` with `L = 0`, set `l' = l`, so
  the `l`-parts of `Inv` are trivially preserved.
- `Clear` sets `l' = [i \in 0..0 |-> _EndNode]`, which satisfies `Inv` exactly
  as in §2.1.

**`Steal(src)`.** The guard gives `src \in List` and `WellFormed(src)`, and
`l' = src`, `result' = None`. So `Inv'` holds directly.

**`Assign(src)`.** Lemma R does not apply, because the reused nodes keep their
addresses but change their values. We check `Inv'` directly. Let
`S == _Addrs(l) \union _Addrs(src)` and `na == _NewAddrsSet(S, L2-L1)`. Then
`DOMAIN l' = 0..L2` and

```
l'[i] = [addr |-> IF i = L2 THEN src[L2].addr
                  ELSE IF i < L1 THEN l[i].addr
                  ELSE na[i-L1+1],
         val  |-> src[i].val]
```

- If `L2 > L1`, the guard is `Cardinality(Addr) - Cardinality(S) >= L2-L1`.
  `S` satisfies the requirements of (C7) by (C3) and (C8), so `na` is
  injective, in `[1..L2-L1 -> Addr]`, and misses `S`. If `L2 <= L1`, the
  `na` branch is never taken, because `i < L2 <= L1`.
- `l' \in List`: every address is in `Addr`, every value `src[i].val` is in
  `Value`, and `L' = L2`.
- (W1): `l'[L2] = [addr |-> src[L2].addr, val |-> src[L2].val] = src[L2]`,
  which is `_EndNode` by (W1) for `src`.
- (W2): for `i < L2`, either `i < L1` and `l'[i].addr = l[i].addr /= NullAddr`
  by (C2), or `i >= L1` and `l'[i].addr = na[i-L1+1] \notin S \ni NullAddr`.
- (W3): take `i, k` with equal addresses. If either one is `L2`, its address
  is `NullAddr`, which (W2) excludes for the other unless both are `L2`. Two
  reused positions (`< L1`) are equal by (W3) for `l`. A reused and a new
  position cannot share an address, because new addresses miss
  `S \supseteq _Addrs(l)`. Two new positions are equal because `na` is
  injective.

**`SetValue(addr, v)`.** Lemma R does not apply either, because one node
keeps its address but changes its value. The guard gives
`addr \in _Addrs(l)` and `addr /= NullAddr`, so `j < L` by (C4) and (C5),
and `l[j].addr = addr`. Then `DOMAIN l' = 0..L` and

```
l'[i] = IF i = j THEN [addr |-> addr, val |-> v] ELSE l[i]
```

so `l'[i].addr = l[i].addr` for every `i`, and only the value at `j` changes.

- `l' \in List`: `addr \in Addr` and `v \in Value`, so `l'[j] \in Node`, and
  `L' = L`.
- (W1): `j /= L`, so `l'[L] = l[L] = _EndNode`.
- (W2) and (W3) depend only on addresses, which are those of `l`.

**`result'`.**
- `PushFront` and `InsertAfter` return `_NewAddr(l) \in Addr`.
- `InsertRangeAfter` returns `addr \in _Addrs(l) \subseteq Addr` when `N = 0`,
  and `newAddrs[N] \in Addr` otherwise.
- `PushRangeFront` returns `Begin(l)`, which is `NullAddr` or `l[0].addr`, so
  it is in `Addr`. Otherwise it returns `newAddrs[N] \in Addr`.
- `EraseAfter` returns `l'[j+1].addr`. Here `j+1 <= L'`: if `j = L-1`, then
  `l' = l` and `j+1 = L`; otherwise `j+1 <= L-1 = L'`. So the result is in
  `Addr`.
- `EraseRangeAfter` returns `end \in _Addrs(l) \subseteq Addr`.
- `PopFront` returns `None` or `l[0].val \in Value`.
- `Reverse`, `Clear`, `Steal`, `Assign`, `SetValue` and `SpliceAfter` return
  `None`.

### 2.3 Conclusion

From §2.1, §2.2 and the standard invariance rule (INV1),
`Spec => []Inv`.

## 3. State invariants

Every one of them follows from `Inv` in each reachable state.

- **`CorrectState`**: this is `Inv`.
- **`EmptyBeginEnd`.** `End(l) = NullAddr`. If `L = 0`, then `Empty(l)` holds
  and `Begin(l) = NullAddr = End(l)`. If `L > 0`, then `Empty(l)` is false and
  `Begin(l) = l[0].addr`, which is not `NullAddr` by (C2) because `0 < L`. So
  `Begin(l) /= End(l)`. Both sides of the `<=>` agree.
- **`UnauthorizedOps`.** This is a state formula with no primes, despite its
  placement in the spec. `End(l) = NullAddr`.
  - `InsertAfter(NullAddr, v)`, `InsertRangeAfter(NullAddr, s)` and
    `EraseAfter(NullAddr)` each have the unprimed conjunct `addr /= End(l)`,
    which is false. So no `l', result'` can satisfy them, and they are not
    `ENABLED`.
  - For `i, j \in 0..L` with `j <= i`, `EraseRangeAfter(l[i].addr, l[j].addr)`
    requires `_IndexOf(l, l[i].addr) < _IndexOf(l, l[j].addr)`. By (C4) this
    is `i < j`, which contradicts `j <= i`. Again the conjunct is unprimed,
    so the action is not `ENABLED`.

## 4. Step invariants

### 4.1 General method

Each property has the form `[][P]_vars` (or `[][P]_l`). To prove
`Spec => [][P]_vars`, it suffices to show that every step `s -> t` of a
behavior of `Spec` satisfies `P` or leaves `vars` unchanged. The state `s` is
reachable, so `Inv` holds in `s` (§2.3).

For the `*Def` properties and `PushFrontNotEmpty`, `P` has the shape
`A => Q`, where `A` is an action (or a quantified action). We prove
`Inv /\ A => Q` for an arbitrary pair `(l', result')`. The step does not even
need to be a `Next` step. Each action defines `l'` and `result'` as explicit
functions of `l`, so `Q` is checked by unfolding the definition. In every case
below, `_IndexOf` in the property is literally the same expression as in the
action, so the `j` (or `b`, `e`) of the action is the `Idx` (or `B`, `E`) of
the property. Lengths come from `L' = K` (Lemma R) or from
`Cardinality(0..n) = n+1`.

### 4.2 `*Def` properties and `PushFrontNotEmpty`

- **`PushFrontNotEmpty`.** `DOMAIN l' = 0..L+1`, so `L' = L+1 >= 1` by (C1),
  and `~Empty(l')` holds.
- **`PushFrontDef`.** `L' = L+1`. `l'[0]` is `newNode`, so `l'[0].val = v`
  and `result' = newNode.addr = l'[0].addr`. For `i \in 1..L`, `i /= 0`, so
  `l'[i] = l[i-1]`.
- **`InsertAfterDef`.** `L' = L+1`. For `i \in 0..L`, the three `CASE` arms
  `i <= j`, `i = j+1` and `i > j+1` are disjoint and exhaustive. They match
  the three `IF` branches of the action: `l[i]`, `newNode` (with `val = v`)
  and `l[i-1]`. Finally `l'[j+1] = newNode`, whose address is `result'`.
- **`InsertRangeAfterDef`.** `L' = L+N`. The `CASE` arms `i <= j`,
  `i \in j+1..j+N` and `i > j+N` match the `IF` branches `l[i]`,
  `[addr |-> newAddrs[i-j], val |-> seqVals[i-j]]` and `l[i-N]`.
  - If `N = 0`, then `newAddrs = <<>>` (C7) and `result' = addr`. Also
    `l'[j] = l[j]`, and `l[j].addr = addr` by (C4).
  - If `N > 0`, then `result' = _Last(newAddrs) = newAddrs[N] = l'[j+N].addr`.
- **`PushRangeFrontDef`.** `L' = L+N`. For `i < N`,
  `l'[i].val = seqVals[i+1]`. Otherwise `l'[i] = l[i-N]`. If `N = 0`, then
  `newAddrs = <<>>` and `result' = Begin(l)`. If `N > 0`, then
  `result' = newAddrs[N] = l'[N-1].addr`.
- **`EraseAfterDef`.** If `j = L-1`, then `l' = l`, which is `UNCHANGED l`.
  Otherwise `DOMAIN l' = 0..L-1`, so `L' = L-1`, and `l'[i]` is `l[i]` for
  `i <= j` and `l[i+1]` otherwise. In both cases
  `result' = l'[j+1].addr` holds verbatim from the action.
- **`EraseRangeAfterDef`.** With `N = e-b-1 >= 0` (§2.2),
  `DOMAIN l' = 0..L-N` and `L-N >= b+1 >= 0`, so `L' = L-N`. For `i <= b`,
  `l'[i] = l[i]`. Otherwise `l'[i] = l[i+N]`. `result' = end` holds verbatim.
- **`PopFrontDef`.** If `L = 0`, then `Empty(l)` holds, `l' = l` (so
  `L' = L`) and `result' = None`. If `L > 0`, then `DOMAIN l' = 0..L-1`, so
  `L' = L-1`, `l'[i] = l[i+1]` and `result' = l[0].val`.
- **`ReverseDef`.** `DOMAIN l' = 0..L`, so `L' = L`. For `i \in 0..L-1`,
  `i /= L`, so `l'[i] = l[L-1-i] = l[L'-i-1]`. `result' = None`.
- **`ClearDef`.** `DOMAIN l' = 0..0`, so `L' = 0` and `Empty(l')` holds.
  `result' = None`.
- **`StealDef`.** `l' = src` and `result' = None` hold verbatim from the
  action.
- **`AssignDef`.** From the explicit form in §2.2, `L' = L2` and
  `l'[i].val = src[i].val`. For `i < L1`, `l'[i].addr = l[i].addr`. For
  `i \in L1..L2-1`, `l'[i].addr = na[i-L1+1] \notin S`, which is
  `_Addrs(l) \union _Addrs(src)`. `result' = None`.
- **`SetValueDef`.** From the explicit form in §2.2, `L' = L`,
  `l'[j].addr = addr`, `l'[j].val = v`, and `l'[i] = l[i]` for `i /= j`.
  `result' = None`.
- **`SpliceAfterDef`.** `L' = L+D` by Lemma R. The `CASE` arms `i <= j`,
  `i \in j+1..j+D` and `i > j+D` match the `IF` branches `l[i]`,
  `src[i-j+b]` and `l[i-D]`. The arms must be disjoint: with overlapping
  arms such as `i <= j` and `i <= j+D`, `CASE` may pick either one, and the
  property is not provable. `result' = None`.

### 4.3 `NewNodesFresh`

This property constrains every step, so we go through `[Next]_vars`. It
only applies to steps that are neither `Assign` nor `SetValue` steps. Both
reuse addresses with new values, so a reused node is "new" while its address
is not. Freshness of the nodes `Assign` adds is stated in `AssignDef`
instead, and `SetValue` adds no node (`SetValueDef`). So the `Assign` and
`SetValue` cases are vacuous.

Stuttering steps and steps with `l' = l` (`EraseAfter` at the last node,
`PopFront` on an empty list) make every node of `l'` a node of `l`, so the
property holds vacuously. Every other action except `Clear` and `Steal`
satisfies Lemma R, and (R-a) is exactly the property. For `SpliceAfter`,
this relies on the disjointness guard: without it, a spliced node could
reuse an address of `l`.

`Clear` and `Steal` need the value part of (W1).
- `Clear` sets `l' = <<_EndNode>>`, and `_EndNode` has address
  `NullAddr \in _Addrs(l)`. The property would fail if `_EndNode` were not
  already a node of `l`. By (W1), `l[L] = _EndNode`, so
  `_EndNode \in _Nodes(l)` and the antecedent is false. Without the value
  part of (W1) the property is not provable: an end node with address
  `NullAddr` but a different value would be allowed.
- `Steal(src)` sets `l' = src`. The end node `src[L2]` is `_EndNode = l[L]`
  by (W1) for both lists, so it is a node of `l`. Any other node `src[k]`
  has `src[k].addr /= NullAddr` by (C8). Its address is in `_Addrs(src)`,
  and the guard `_Addrs(src) \intersect _Addrs(l) = {NullAddr}` then gives
  `src[k].addr \notin _Addrs(l)`.

### 4.4 `InsertPushReverseDoNotLoseNodes`

The antecedent says the step satisfies one of `InsertAfter`,
`InsertRangeAfter`, `PushFront`, `PushRangeFront` or `Reverse` for some
arguments. Those arguments satisfy the action's guard, so the table in §2.2
applies. For each of these actions, `σ` is onto `0..L`, so (R-c) gives that
every `l[i]` equals some `l'[k]`. Explicitly:

| Action | `l[i]` equals |
|---|---|
| `PushFront` | `l'[i+1]` |
| `InsertAfter` | `l'[i]` if `i <= j`, else `l'[i+1]` |
| `InsertRangeAfter` | `l'[i]` if `i <= j`, else `l'[i+N]` |
| `PushRangeFront` | `l'[i+N]` |
| `Reverse` | `l'[L-1-i]` if `i < L`, else `l'[L]` |

### 4.5 `ErasePopReverseDoNotGainNodes`

The antecedent says the step satisfies `EraseAfter`, `EraseRangeAfter`,
`PopFront` or `Reverse` for some arguments. In the degenerate cases
(`EraseAfter` at the last node, `PopFront` on an empty list), `l' = l` and
the property is trivial. Otherwise these rows of §2.2 have `Fr = {}`, so
(R-b) gives that every `l'[k]` equals `l[σ(k)]`.

## 5. Summary

| Property | Kind | Holds | Key ingredients |
|---|---|---|---|
| `CorrectState` | state | yes | Lemma R; direct proofs for `Assign` and `SetValue`; (C6), (C7) for the `CHOOSE` witnesses |
| `EmptyBeginEnd` | state | yes | (C2) |
| `UnauthorizedOps` | state | yes | `End(l) = NullAddr`; (C4) |
| `PushFrontNotEmpty` | step | yes | (C1) |
| `*Def` (13 properties) | step | yes | Unfolding definitions; (C4), (C7) for `result'` |
| `NewNodesFresh` | step | yes | (R-a); (W1) for `Clear` and `Steal` |
| `InsertPushReverseDoNotLoseNodes` | step | yes | (R-c) |
| `ErasePopReverseDoNotGainNodes` | step | yes | (R-b) |

Remarks:

1. `TypeOK` alone is not inductive. `CorrectState`, i.e.
   `TypeOK /\ WellFormed(l)`, is. The value part of (W1) is needed only for
   `NewNodesFresh`.
2. The arguments never use finiteness of `Addr` or `Value`. They hold for
   any constants satisfying `Axioms`. When `Addr` is infinite, the guards of
   `InsertRangeAfter` and `PushRangeFront` involve an unspecified
   `Cardinality(Addr)`. This can only disable those actions, never make them
   unsafe.
3. These hand proofs are checked mechanically with TLAPM in `proofs.tla`.
   It proves Lemma R once (`Relink`), reuses it for each action, and proves
   `Assign` and `SetValue` directly (`AssignCorrect`, `SetValueCorrect`).
