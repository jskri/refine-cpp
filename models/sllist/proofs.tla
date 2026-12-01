------------------------------ MODULE proofs ------------------------------
(***************************************************************************)
(* TLAPM proofs of the invariants of `sllist`, following proofs.md.        *)
(*                                                                         *)
(* Main results:                                                           *)
(*   - InvCorrectState: Spec => []CorrectState (state invariant).          *)
(*   - InvCorrectStep:  Spec => [][CorrectStep]_vars (step invariant).     *)
(*   - One corollary per step property (PushFrontDef, NewNodesFresh...).   *)
(*   - EmptyBeginEnd and UnauthorizedOps are state invariants.             *)
(*                                                                         *)
(* Sections:                                                               *)
(*   A. Generic lemmas: list shape, length, injective sequences.           *)
(*   B. Consequences of CorrectState (proofs.md, facts C1-C7).             *)
(*   C. Relinking lemma (proofs.md, Lemma R).                              *)
(*   D. CorrectState is preserved by each action (Assign and SetValue     *)
(*      directly).                                                         *)
(*   E. CorrectState is a state invariant.                                 *)
(*   F. Explicit form of each action under CorrectState.                   *)
(*   G. Each conjunct of CorrectStep holds (proofs.md, section 4).         *)
(*   H. CorrectStep is a step invariant.                                   *)
(*   I. Corollaries: each step property of `sllist`.                       *)
(*   J. Corollaries: EmptyBeginEnd and UnauthorizedOps.                    *)
(***************************************************************************)

EXTENDS main, Integers, Sequences, FiniteSets, FiniteSetTheorems,
        NaturalsInduction, TLAPS

-----------------------------------------------------------------------------
(* A. Generic lemmas *)

LEMMA LenLInterval ==
  ASSUME NEW f, NEW n \in Int, n >= -1, DOMAIN f = 0..n
  PROVE  _LenL(f) = n
BY FS_Interval DEF _LenL

LEMMA LenLPrime ==
  ASSUME NEW K \in Int, K >= -1, DOMAIN l' = 0..K
  PROVE  _LenL(l') = K
<1>1. DOMAIN l' = 0..K
  OBVIOUS
<1>. QED BY <1>1, LenLInterval

LEMMA EndNodeType ==
  _EndNode \in Node /\ _EndNode.addr = NullAddr
BY Axioms DEF _EndNode, Node

LEMMA ListIff ==
  ASSUME NEW f
  PROVE  f \in List <=> \E n \in Nat : f \in [0..n -> Node]
<1>1. ASSUME f \in List PROVE \E n \in Nat : f \in [0..n -> Node]
  <2>1. PICK m \in Nat \ {0} : f \in [0..m-1 -> Node]
    BY <1>1 DEF List
  <2>. QED BY <2>1
<1>2. ASSUME NEW n \in Nat, f \in [0..n -> Node] PROVE f \in List
  <2>1. n+1 \in Nat \ {0} /\ (n+1)-1 = n
    OBVIOUS
  <2>. QED BY <1>2, <2>1 DEF List
<1>. QED BY <1>1, <1>2

(* Injective sequences of length `n` over `S`. *)
InjSeqs(S, n) ==
  {x \in [1..n -> S] : \A i, j \in DOMAIN x : x[i] = x[j] => i = j}

LEMMA FiniteInjection ==
  ASSUME NEW S, IsFiniteSet(S), NEW n \in 0..Cardinality(S)
  PROVE  InjSeqs(S, n) /= {}
<1>1. Cardinality(S) \in Nat /\ ExistsBijection(1..Cardinality(S), S)
  BY FS_CardinalityType
<1>2. PICK b \in Bijection(1..Cardinality(S), S) : TRUE
  BY <1>1 DEF ExistsBijection
<1>3. [i \in 1..n |-> b[i]] \in InjSeqs(S, n)
  BY <1>1, <1>2 DEF Bijection, Injection, IsInjective, InjSeqs
<1>. QED BY <1>3

LEMMA InfiniteInjection ==
  ASSUME NEW S, ~ IsFiniteSet(S)
  PROVE  \A n \in Nat : InjSeqs(S, n) /= {}
<1>. DEFINE P(n) == InjSeqs(S, n) /= {}
<1>1. P(0)
  <2>1. [i \in 1..0 |-> CHOOSE s \in S : TRUE] \in InjSeqs(S, 0)
    BY DEF InjSeqs
  <2>. QED BY <2>1
<1>2. ASSUME NEW n \in Nat, P(n) PROVE P(n+1)
  <2>1. PICK x \in InjSeqs(S, n) : TRUE
    BY <1>2
  <2>. DEFINE R == {x[i] : i \in 1..n}
  <2>2. IsFiniteSet(R)
    <3>1. IsFiniteSet(1..n)
      BY FS_Interval
    <3>2. x \in Surjection(1..n, R)
      BY <2>1 DEF InjSeqs, Surjection
    <3>. QED BY <3>1, <3>2, FS_Surjection
  <2>3. PICK s \in S : s \notin R
    <3>1. SUFFICES ASSUME S \subseteq R PROVE FALSE
      OBVIOUS
    <3>. QED BY <3>1, <2>2, FS_Subset
  <2>4. [i \in 1..n+1 |-> IF i = n+1 THEN s ELSE x[i]] \in InjSeqs(S, n+1)
    BY <2>1, <2>3 DEF InjSeqs
  <2>. QED BY <2>4 DEF P
<1>3. \A n \in Nat : P(n) => P(n+1)
  BY <1>2
<1>. HIDE DEF P
<1>4. \A n \in Nat : P(n)
  BY <1>1, <1>3, NatInduction, Isa
<1>. QED BY <1>4 DEF P

LEMMA SeqOfFun ==
  ASSUME NEW S, NEW N \in Nat, NEW x \in [1..N -> S]
  PROVE  /\ x = <<>> <=> N = 0
         /\ N > 0 => _Last(x) = x[N]
<1>1. x \in Seq(S) /\ Len(x) = N
  OBVIOUS
<1>. QED BY <1>1 DEF _Last

-----------------------------------------------------------------------------
(* B. Consequences of CorrectState and WellFormed (proofs.md, C1-C7) *)

(* Shape, null address and addresses of any well-formed list `f`. They are
   instantiated with `l` below, and also used for the `src` argument of
   Steal and Assign. *)

LEMMA ListShape ==
  ASSUME NEW f \in List
  PROVE  /\ _LenL(f) \in Nat
         /\ DOMAIN f = 0.._LenL(f)
         /\ f \in [0.._LenL(f) -> Node]
<1>1. PICK n \in Nat : f \in [0..n -> Node]
  BY ListIff
<1>2. DOMAIN f = 0..n
  BY <1>1
<1>3. _LenL(f) = n
  BY <1>2, LenLInterval
<1>. QED BY <1>1, <1>3

LEMMA ListNull ==
  ASSUME NEW f \in List, WellFormed(f)
  PROVE  \A k \in 0.._LenL(f) : f[k].addr = NullAddr <=> k = _LenL(f)
BY ListShape, EndNodeType DEF WellFormed

LEMMA ListAddrs ==
  ASSUME NEW f \in List, WellFormed(f)
  PROVE  /\ _Addrs(f) = {f[k].addr : k \in 0.._LenL(f)}
         /\ IsFiniteSet(_Addrs(f))
         /\ _Addrs(f) \subseteq Addr
         /\ NullAddr \in _Addrs(f)
<1>1. _Addrs(f) = {f[k].addr : k \in 0.._LenL(f)}
  BY ListShape DEF _Addrs, _Nodes, _Range
<1>2. IsFiniteSet(_Addrs(f))
  <2>1. IsFiniteSet(0.._LenL(f))
    BY ListShape, FS_Interval
  <2>2. [k \in 0.._LenL(f) |-> f[k].addr] \in Surjection(0.._LenL(f), _Addrs(f))
    BY <1>1 DEF Surjection
  <2>. QED BY <2>1, <2>2, FS_Surjection
<1>3. _Addrs(f) \subseteq Addr
  <2>1. \A k \in 0.._LenL(f) : f[k].addr \in Addr
    BY ListShape DEF Node
  <2>. QED BY <1>1, <2>1
<1>4. NullAddr \in _Addrs(f)
  <2>1. _LenL(f) \in 0.._LenL(f) /\ f[_LenL(f)].addr = NullAddr
    BY ListShape, ListNull
  <2>. QED BY <1>1, <2>1
<1>. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA ListIndexOf ==
  ASSUME NEW f \in List, WellFormed(f), NEW a \in _Addrs(f)
  PROVE  /\ _IndexOf(f, a) \in 0.._LenL(f)
         /\ f[_IndexOf(f, a)].addr = a
         /\ \A k \in 0.._LenL(f) : f[k].addr = a => k = _IndexOf(f, a)
<1>1. \E k \in 0.._LenL(f) : f[k].addr = a
  BY ListAddrs
<1>2. _IndexOf(f, a) \in 0.._LenL(f) /\ f[_IndexOf(f, a)].addr = a
  BY <1>1 DEF _IndexOf
<1>. QED BY <1>2, ListShape DEF WellFormed

LEMMA C1_Shape ==
  ASSUME CorrectState
  PROVE  /\ _LenL(l) \in Nat
         /\ DOMAIN l = 0.._LenL(l)
         /\ l \in [0.._LenL(l) -> Node]
BY ListShape DEF CorrectState, TypeOK

LEMMA C2_Null ==
  ASSUME CorrectState
  PROVE  \A k \in 0.._LenL(l) : l[k].addr = NullAddr <=> k = _LenL(l)
BY ListNull DEF CorrectState, TypeOK

LEMMA C3_Addrs ==
  ASSUME CorrectState
  PROVE  /\ _Addrs(l) = {l[k].addr : k \in 0.._LenL(l)}
         /\ IsFiniteSet(_Addrs(l))
         /\ _Addrs(l) \subseteq Addr
         /\ NullAddr \in _Addrs(l)
BY ListAddrs DEF CorrectState, TypeOK

LEMMA C4_IndexOf ==
  ASSUME CorrectState, NEW a \in _Addrs(l)
  PROVE  /\ _IndexOf(l, a) \in 0.._LenL(l)
         /\ l[_IndexOf(l, a)].addr = a
         /\ \A k \in 0.._LenL(l) : l[k].addr = a => k = _IndexOf(l, a)
<1>1. \E k \in 0.._LenL(l) : l[k].addr = a
  BY C3_Addrs
<1>2. _IndexOf(l, a) \in 0.._LenL(l) /\ l[_IndexOf(l, a)].addr = a
  BY <1>1 DEF _IndexOf
<1>. QED BY <1>2, C1_Shape DEF CorrectState, WellFormed

LEMMA C5_NotEnd ==
  ASSUME CorrectState, NEW a \in _Addrs(l), a /= NullAddr
  PROVE  _IndexOf(l, a) \in 0.._LenL(l)-1
BY C1_Shape, C2_Null, C4_IndexOf

LEMMA C6_NewAddr ==
  ASSUME CorrectState, _Addrs(l) /= Addr
  PROVE  /\ _NewAddr(l) \in Addr
         /\ _NewAddr(l) \notin _Addrs(l)
         /\ _NewAddr(l) /= NullAddr
<1>1. \E x \in Addr : x \notin (_Addrs(l) \union {NullAddr})
  <2>1. _Addrs(l) \subseteq Addr /\ NullAddr \in _Addrs(l)
    BY C3_Addrs
  <2>2. \E x \in Addr : x \notin _Addrs(l)
    BY <2>1, Zenon
  <2>. QED BY <2>1, <2>2
<1>. QED BY <1>1, Zenon DEF _NewAddr

(* Fresh addresses avoiding a finite set `S` of used addresses, which
   contains NullAddr. *)
LEMMA C7_NewAddrsSet ==
  ASSUME NEW S, IsFiniteSet(S), S \subseteq Addr, NullAddr \in S,
         NEW N \in Nat, Cardinality(Addr) - Cardinality(S) >= N
  PROVE  /\ _NewAddrsSet(S, N) \in [1..N -> Addr]
         /\ \A i \in 1..N : _NewAddrsSet(S, N)[i] \notin S
         /\ \A i \in 1..N : _NewAddrsSet(S, N)[i] /= NullAddr
         /\ \A i, j \in 1..N : _NewAddrsSet(S, N)[i] = _NewAddrsSet(S, N)[j] => i = j
<1>. DEFINE F == Addr \ S
<1>1. InjSeqs(F, N) /= {}
  <2>1. CASE IsFiniteSet(Addr)
    <3>1. IsFiniteSet(F) /\ Cardinality(F) = Cardinality(Addr) - Cardinality(S)
      <4>1. Addr \cap S = S
        OBVIOUS
      <4>. QED BY <2>1, <4>1, FS_Difference
    <3>2. Cardinality(F) \in Nat
      BY <3>1, FS_CardinalityType
    <3>. QED BY <3>1, <3>2, FiniteInjection
  <2>2. CASE ~ IsFiniteSet(Addr)
    <3>1. ~ IsFiniteSet(F)
      <4>1. SUFFICES ASSUME IsFiniteSet(F) PROVE FALSE
        OBVIOUS
      <4>2. IsFiniteSet(F \cup S)
        BY <4>1, FS_Union
      <4>3. Addr \subseteq F \cup S
        OBVIOUS
      <4>. QED BY <2>2, <4>2, <4>3, FS_Subset
    <3>. QED BY <3>1, InfiniteInjection
  <2>. QED BY <2>1, <2>2
<1>2. PICK y \in InjSeqs(F, N) : TRUE
  BY <1>1
<1>3. /\ y \in [1..N -> Addr]
      /\ (_Range(y) \intersect (S \union {NullAddr})) = {}
      /\ \A i, j \in DOMAIN y : y[i] = y[j] => i = j
  BY <1>2 DEF InjSeqs, _Range
<1>. DEFINE x == _NewAddrsSet(S, N)
<1>4. /\ x \in [1..N -> Addr]
      /\ (_Range(x) \intersect (S \union {NullAddr})) = {}
      /\ \A i, j \in DOMAIN x : x[i] = x[j] => i = j
  BY <1>3, Zenon DEF _NewAddrsSet
<1>5. \A i \in 1..N : x[i] \notin S /\ x[i] /= NullAddr
  BY <1>4 DEF _Range
<1>. QED BY <1>4, <1>5

LEMMA C7_NewAddrs ==
  ASSUME CorrectState, NEW N \in Nat,
         Cardinality(Addr) - Cardinality(_Addrs(l)) >= N
  PROVE  /\ _NewAddrs(l, N) \in [1..N -> Addr]
         /\ \A i \in 1..N : _NewAddrs(l, N)[i] \notin _Addrs(l)
         /\ \A i \in 1..N : _NewAddrs(l, N)[i] /= NullAddr
         /\ \A i, j \in 1..N : _NewAddrs(l, N)[i] = _NewAddrs(l, N)[j] => i = j
BY C3_Addrs, C7_NewAddrsSet DEF _NewAddrs


-----------------------------------------------------------------------------
(* C. Relinking lemma (proofs.md, Lemma R): the new list keeps old nodes
   through an injective map `sigma` that sends the last index to the last
   index, and adds nodes with fresh, pairwise distinct addresses at
   positions `Fr`. *)

LEMMA Relink ==
  ASSUME CorrectState,
         NEW K \in Nat, NEW Fr \in SUBSET (0..K), K \notin Fr,
         NEW sigma \in [(0..K) \ Fr -> 0.._LenL(l)],
         \A i, k \in (0..K) \ Fr : sigma[i] = sigma[k] => i = k,
         sigma[K] = _LenL(l),
         l' \in [0..K -> Node],
         \A i \in (0..K) \ Fr : l'[i] = l[sigma[i]],
         \A i \in Fr : l'[i].addr \notin _Addrs(l),
         \A i, k \in Fr : l'[i].addr = l'[k].addr => i = k,
         result' \in Addr \union Value \union {None}
  PROVE  CorrectState' /\ _LenL(l') = K
<1>1. _LenL(l') = K
  <2>1. DOMAIN l' = 0..K
    OBVIOUS
  <2>. QED BY <2>1, LenLInterval
<1>2. TypeOK'
  BY ListIff DEF TypeOK
<1>3. l'[K] = _EndNode
  BY C1_Shape DEF CorrectState, WellFormed
<1>4. ASSUME NEW i \in 0..K-1 PROVE l'[i].addr /= NullAddr
  <2>1. CASE i \in Fr
    BY <1>4, <2>1, C3_Addrs
  <2>2. CASE i \notin Fr
    <3>1. sigma[i] \in 0.._LenL(l) /\ sigma[i] /= _LenL(l)
      BY <1>4, <2>2
    <3>. QED BY <1>4, <2>2, <3>1, C2_Null
  <2>. QED BY <2>1, <2>2
<1>5. ASSUME NEW i \in 0..K, NEW k \in 0..K, l'[i].addr = l'[k].addr
      PROVE  i = k
  <2>1. CASE i \notin Fr /\ k \notin Fr
    <3>1. l[sigma[i]].addr = l[sigma[k]].addr
      BY <1>5, <2>1
    <3>2. sigma[i] = sigma[k]
      BY <2>1, <3>1, C1_Shape DEF CorrectState, WellFormed
    <3>. QED BY <2>1, <3>2
  <2>2. CASE i \in Fr /\ k \notin Fr
    BY <1>5, <2>2, C3_Addrs
  <2>3. CASE i \notin Fr /\ k \in Fr
    BY <1>5, <2>3, C3_Addrs
  <2>4. CASE i \in Fr /\ k \in Fr
    BY <1>5, <2>4
  <2>. QED BY <2>1, <2>2, <2>3, <2>4
<1>6. WellFormed(l')
  BY <1>1, <1>3, <1>4, <1>5 DEF WellFormed
<1>. QED BY <1>1, <1>2, <1>6 DEF CorrectState


-----------------------------------------------------------------------------
(* D. One lemma per action *)

LEMMA InitCorrect ==
  ASSUME Init
  PROVE  CorrectState
<1>1. DOMAIN l = 0..0 /\ l[0] = _EndNode
  BY DEF Init
<1>2. _LenL(l) = 0
  BY <1>1, LenLInterval
<1>3. l \in [0..0 -> Node]
  BY EndNodeType DEF Init
<1>4. TypeOK
  BY <1>3, ListIff DEF Init, TypeOK
<1>. QED BY <1>1, <1>2, <1>4, EndNodeType
         DEF CorrectState, WellFormed

LEMMA ClearCorrect ==
  ASSUME CorrectState, Clear
  PROVE  CorrectState'
<1>1. DOMAIN l' = 0..0 /\ l'[0] = _EndNode
  BY DEF Clear
<1>2. _LenL(l') = 0
  BY <1>1, LenLInterval
<1>3. l' \in [0..0 -> Node]
  BY EndNodeType DEF Clear
<1>4. TypeOK'
  BY <1>3, ListIff DEF Clear, TypeOK
<1>. QED BY <1>1, <1>2, <1>4, EndNodeType
         DEF CorrectState, WellFormed

LEMMA UnchangedCorrect ==
  ASSUME CorrectState, UNCHANGED vars
  PROVE  CorrectState'
BY DEF vars, CorrectState, TypeOK, WellFormed

LEMMA PushFrontCorrect ==
  ASSUME CorrectState, NEW v \in Value, PushFront(v)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            nn == [addr |-> _NewAddr(l), val |-> v]
            sigma == [i \in (0..L+1) \ {0} |-> i-1]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
  BY C6_NewAddr DEF PushFront
<1>3. l' = [i \in 0..L+1 |-> IF i = 0 THEN nn ELSE l[i-1]] /\ result' = _NewAddr(l)
  BY DEF PushFront
<1>4. /\ L+1 \in Nat
      /\ {0} \in SUBSET (0..L+1) /\ L+1 \notin {0}
      /\ sigma \in [(0..L+1) \ {0} -> 0..L]
      /\ \A i, k \in (0..L+1) \ {0} : sigma[i] = sigma[k] => i = k
      /\ sigma[L+1] = L
      /\ l' \in [0..L+1 -> Node]
      /\ \A i \in (0..L+1) \ {0} : l'[i] = l[sigma[i]]
      /\ \A i \in {0} : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in {0} : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>2, <1>3 DEF Node
<1>. HIDE DEF sigma
<1>. QED BY <1>4, Relink


LEMMA SameListCorrect ==
  ASSUME CorrectState, l' = l, result' \in Addr \union Value \union {None}
  PROVE  CorrectState'
BY DEF CorrectState, TypeOK, WellFormed

LEMMA InsertAfterCorrect ==
  ASSUME CorrectState, NEW addr \in Addr, NEW v \in Value, InsertAfter(addr, v)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            j == _IndexOf(l, addr)
            nn == [addr |-> _NewAddr(l), val |-> v]
            sigma == [i \in (0..L+1) \ {j+1} |-> IF i <= j THEN i ELSE i-1]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. j \in 0..L-1
  BY C5_NotEnd DEF InsertAfter, End
<1>3. _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
  BY C6_NewAddr DEF InsertAfter
<1>4. /\ l' = [i \in 0..L+1 |-> IF i <= j THEN l[i] ELSE IF i = j+1 THEN nn ELSE l[i-1]]
      /\ result' = _NewAddr(l)
  BY DEF InsertAfter
<1>5. /\ L+1 \in Nat
      /\ {j+1} \in SUBSET (0..L+1) /\ L+1 \notin {j+1}
      /\ sigma \in [(0..L+1) \ {j+1} -> 0..L]
      /\ \A i, k \in (0..L+1) \ {j+1} : sigma[i] = sigma[k] => i = k
      /\ sigma[L+1] = L
      /\ l' \in [0..L+1 -> Node]
      /\ \A i \in (0..L+1) \ {j+1} : l'[i] = l[sigma[i]]
      /\ \A i \in {j+1} : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in {j+1} : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>2, <1>3, <1>4 DEF Node
<1>. HIDE DEF sigma
<1>. QED BY <1>5, Relink

LEMMA InsertRangeAfterCorrect ==
  ASSUME CorrectState, NEW addr \in Addr, NEW seqVals \in Seq(Value),
         InsertRangeAfter(addr, seqVals)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            N == Len(seqVals)
            j == _IndexOf(l, addr)
            na == _NewAddrs(l, N)
            Fr == (j+1)..(j+N)
            sigma == [i \in (0..L+N) \ Fr |-> IF i <= j THEN i ELSE i-N]
<1>1. L \in Nat /\ l \in [0..L -> Node] /\ N \in Nat
  BY C1_Shape
<1>2. j \in 0..L-1 /\ addr \in _Addrs(l)
  BY C5_NotEnd DEF InsertRangeAfter, End
<1>3. /\ na \in [1..N -> Addr]
      /\ \A i \in 1..N : na[i] \notin _Addrs(l)
      /\ \A i, k \in 1..N : na[i] = na[k] => i = k
  BY <1>1, C7_NewAddrs DEF InsertRangeAfter
<1>4. /\ l' = [i \in 0..L+N |->
                 IF i <= j THEN l[i]
                 ELSE IF i <= j+N THEN [addr |-> na[i-j], val |-> seqVals[i-j]]
                 ELSE l[i-N]]
      /\ result' = IF na = <<>> THEN addr ELSE _Last(na)
  BY DEF InsertRangeAfter
<1>5. result' \in Addr
  BY <1>1, <1>3, <1>4, SeqOfFun
<1>6. /\ L+N \in Nat
      /\ Fr \in SUBSET (0..L+N) /\ L+N \notin Fr
      /\ sigma \in [(0..L+N) \ Fr -> 0..L]
      /\ \A i, k \in (0..L+N) \ Fr : sigma[i] = sigma[k] => i = k
      /\ sigma[L+N] = L
      /\ l' \in [0..L+N -> Node]
      /\ \A i \in (0..L+N) \ Fr : l'[i] = l[sigma[i]]
      /\ \A i \in Fr : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in Fr : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Node
<1>. HIDE DEF sigma, Fr
<1>. QED BY <1>6, Relink

LEMMA PushRangeFrontCorrect ==
  ASSUME CorrectState, NEW seqVals \in Seq(Value), PushRangeFront(seqVals)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            N == Len(seqVals)
            na == _NewAddrs(l, N)
            Fr == 0..N-1
            sigma == [i \in (0..L+N) \ Fr |-> i-N]
<1>1. L \in Nat /\ l \in [0..L -> Node] /\ N \in Nat
  BY C1_Shape
<1>3. /\ na \in [1..N -> Addr]
      /\ \A i \in 1..N : na[i] \notin _Addrs(l)
      /\ \A i, k \in 1..N : na[i] = na[k] => i = k
  BY <1>1, C7_NewAddrs DEF PushRangeFront
<1>4. /\ l' = [i \in 0..L+N |->
                 IF i < N THEN [addr |-> na[i+1], val |-> seqVals[i+1]]
                 ELSE l[i-N]]
      /\ result' = IF na = <<>> THEN Begin(l) ELSE _Last(na)
  BY DEF PushRangeFront
<1>5. result' \in Addr
  <2>1. Begin(l) \in Addr
    BY <1>1, Axioms DEF Begin, Node
  <2>. QED BY <1>1, <1>3, <1>4, <2>1, SeqOfFun
<1>6. /\ L+N \in Nat
      /\ Fr \in SUBSET (0..L+N) /\ L+N \notin Fr
      /\ sigma \in [(0..L+N) \ Fr -> 0..L]
      /\ \A i, k \in (0..L+N) \ Fr : sigma[i] = sigma[k] => i = k
      /\ sigma[L+N] = L
      /\ l' \in [0..L+N -> Node]
      /\ \A i \in (0..L+N) \ Fr : l'[i] = l[sigma[i]]
      /\ \A i \in Fr : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in Fr : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>3, <1>4, <1>5 DEF Node
<1>. HIDE DEF sigma, Fr
<1>. QED BY <1>6, Relink

LEMMA EraseAfterCorrect ==
  ASSUME CorrectState, NEW addr \in Addr, EraseAfter(addr)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            j == _IndexOf(l, addr)
            sigma == [i \in (0..L-1) \ {} |-> IF i <= j THEN i ELSE i+1]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. j \in 0..L-1
  BY C5_NotEnd DEF EraseAfter, End
<1>3. CASE j = L-1
  <2>0. l' = l /\ result' = l'[j+1].addr
    BY <1>3 DEF EraseAfter
  <2>1. l' = l /\ result' = l[L].addr
    BY <1>1, <1>3, <2>0
  <2>2. result' \in Addr
    BY <1>1, <2>1 DEF Node
  <2>. QED BY <2>1, <2>2, SameListCorrect
<1>4. CASE j /= L-1
  <2>1. /\ l' = [i \in 0..L-1 |-> IF i <= j THEN l[i] ELSE l[i+1]]
        /\ result' = l'[j+1].addr
    BY <1>4 DEF EraseAfter
  <2>2. /\ L-1 \in Nat
        /\ {} \in SUBSET (0..L-1) /\ L-1 \notin {}
        /\ sigma \in [(0..L-1) \ {} -> 0..L]
        /\ \A i, k \in (0..L-1) \ {} : sigma[i] = sigma[k] => i = k
        /\ sigma[L-1] = L
        /\ l' \in [0..L-1 -> Node]
        /\ \A i \in (0..L-1) \ {} : l'[i] = l[sigma[i]]
        /\ \A i \in {} : l'[i].addr \notin _Addrs(l)
        /\ \A i, k \in {} : l'[i].addr = l'[k].addr => i = k
        /\ result' \in Addr \union Value \union {None}
    BY <1>1, <1>2, <1>4, <2>1 DEF Node
  <2>. HIDE DEF sigma
  <2>. QED BY <2>2, Relink
<1>. QED BY <1>3, <1>4

LEMMA EraseRangeAfterCorrect ==
  ASSUME CorrectState, NEW begin \in Addr, NEW end \in Addr,
         EraseRangeAfter(begin, end)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            b == _IndexOf(l, begin)
            e == _IndexOf(l, end)
            D == e-b-1
            sigma == [i \in (0..L-D) \ {} |-> IF i <= b THEN i ELSE i+D]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. b \in 0..L /\ e \in 0..L /\ b < e
  BY C4_IndexOf DEF EraseRangeAfter
<1>3. /\ l' = [i \in 0..L-D |-> IF i <= b THEN l[i] ELSE l[i+D]]
      /\ result' = end
  BY DEF EraseRangeAfter
<1>4. /\ L-D \in Nat
      /\ {} \in SUBSET (0..L-D) /\ L-D \notin {}
      /\ sigma \in [(0..L-D) \ {} -> 0..L]
      /\ \A i, k \in (0..L-D) \ {} : sigma[i] = sigma[k] => i = k
      /\ sigma[L-D] = L
      /\ l' \in [0..L-D -> Node]
      /\ \A i \in (0..L-D) \ {} : l'[i] = l[sigma[i]]
      /\ \A i \in {} : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in {} : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>2, <1>3 DEF Node
<1>. HIDE DEF sigma, D
<1>. QED BY <1>4, Relink

LEMMA PopFrontCorrect ==
  ASSUME CorrectState, PopFront
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            sigma == [i \in (0..L-1) \ {} |-> i+1]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. CASE L = 0
  <2>1. l' = l /\ result' = None
    BY <1>2 DEF PopFront, Empty
  <2>. QED BY <2>1, SameListCorrect
<1>3. CASE L /= 0
  <2>1. l' = [i \in 0..L-1 |-> l[i+1]] /\ result' = l[0].val
    BY <1>3 DEF PopFront, Empty
  <2>2. /\ L-1 \in Nat
        /\ {} \in SUBSET (0..L-1) /\ L-1 \notin {}
        /\ sigma \in [(0..L-1) \ {} -> 0..L]
        /\ \A i, k \in (0..L-1) \ {} : sigma[i] = sigma[k] => i = k
        /\ sigma[L-1] = L
        /\ l' \in [0..L-1 -> Node]
        /\ \A i \in (0..L-1) \ {} : l'[i] = l[sigma[i]]
        /\ \A i \in {} : l'[i].addr \notin _Addrs(l)
        /\ \A i, k \in {} : l'[i].addr = l'[k].addr => i = k
        /\ result' \in Addr \union Value \union {None}
    BY <1>1, <1>3, <2>1 DEF Node
  <2>. HIDE DEF sigma
  <2>. QED BY <2>2, Relink
<1>. QED BY <1>2, <1>3

LEMMA ReverseCorrect ==
  ASSUME CorrectState, Reverse
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            sigma == [i \in (0..L) \ {} |-> IF i = L THEN L ELSE L-1-i]
<1>1. L \in Nat /\ l \in [0..L -> Node]
  BY C1_Shape
<1>2. l' = [i \in 0..L |-> IF i = L THEN l[i] ELSE l[L-1-i]] /\ result' = None
  BY DEF Reverse
<1>3. /\ L \in Nat
      /\ {} \in SUBSET (0..L) /\ L \notin {}
      /\ sigma \in [(0..L) \ {} -> 0..L]
      /\ \A i, k \in (0..L) \ {} : sigma[i] = sigma[k] => i = k
      /\ sigma[L] = L
      /\ l' \in [0..L -> Node]
      /\ \A i \in (0..L) \ {} : l'[i] = l[sigma[i]]
      /\ \A i \in {} : l'[i].addr \notin _Addrs(l)
      /\ \A i, k \in {} : l'[i].addr = l'[k].addr => i = k
      /\ result' \in Addr \union Value \union {None}
  BY <1>1, <1>2
<1>. HIDE DEF sigma
<1>. QED BY <1>3, Relink

LEMMA StealCorrect ==
  ASSUME CorrectState, NEW src \in List, Steal(src)
  PROVE  CorrectState'
BY DEF Steal, CorrectState, TypeOK

(* Explicit form of Assign. Relink does not apply because values change,
   so AssignCorrect is proved directly; this lemma is also reused by
   AssignDefCorrect. *)
LEMMA AssignFacts ==
  ASSUME CorrectState, NEW src \in List, Assign(src)
  PROVE  LET L1 == _LenL(l)
             L2 == _LenL(src)
             S  == _Addrs(l) \union _Addrs(src)
             na == _NewAddrsSet(S, L2-L1)
         IN  /\ L1 \in Nat /\ l \in [0..L1 -> Node]
             /\ L2 \in Nat /\ src \in [0..L2 -> Node] /\ WellFormed(src)
             /\ L2 > L1 =>
                  /\ na \in [1..L2-L1 -> Addr]
                  /\ \A i \in 1..L2-L1 : na[i] \notin S /\ na[i] /= NullAddr
                  /\ \A i, k \in 1..L2-L1 : na[i] = na[k] => i = k
             /\ l' = [i \in 0..L2 |->
                        [addr |-> IF i = L2 THEN src[i].addr
                                  ELSE IF i < L1 THEN l[i].addr
                                  ELSE na[i-L1+1],
                         val  |-> src[i].val]]
             /\ result' = None
             /\ _LenL(l') = L2
<1>. DEFINE L1 == _LenL(l)
            L2 == _LenL(src)
            S  == _Addrs(l) \union _Addrs(src)
            na == _NewAddrsSet(S, L2-L1)
<1>1. L1 \in Nat /\ l \in [0..L1 -> Node]
  BY C1_Shape
<1>2. L2 \in Nat /\ src \in [0..L2 -> Node] /\ WellFormed(src)
  BY ListShape DEF Assign
<1>3. ASSUME L2 > L1
      PROVE  /\ na \in [1..L2-L1 -> Addr]
             /\ \A i \in 1..L2-L1 : na[i] \notin S /\ na[i] /= NullAddr
             /\ \A i, k \in 1..L2-L1 : na[i] = na[k] => i = k
  <2>1. /\ IsFiniteSet(S) /\ S \subseteq Addr /\ NullAddr \in S
    BY <1>2, C3_Addrs, ListAddrs, FS_Union
  <2>2. L2-L1 \in Nat /\ Cardinality(Addr) - Cardinality(S) >= L2-L1
    BY <1>1, <1>2, <1>3 DEF Assign
  <2>. QED BY <2>1, <2>2, C7_NewAddrsSet
<1>4. /\ l' = [i \in 0..L2 |->
                 [addr |-> IF i = L2 THEN src[i].addr
                           ELSE IF i < L1 THEN l[i].addr
                           ELSE na[i-L1+1],
                  val  |-> src[i].val]]
      /\ result' = None
  BY DEF Assign
<1>5. _LenL(l') = L2
  BY <1>2, <1>4, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA AssignCorrect ==
  ASSUME CorrectState, NEW src \in List, Assign(src)
  PROVE  CorrectState'
<1>. DEFINE L1 == _LenL(l)
            L2 == _LenL(src)
            S  == _Addrs(l) \union _Addrs(src)
            na == _NewAddrsSet(S, L2-L1)
<1>1. /\ L1 \in Nat /\ l \in [0..L1 -> Node]
      /\ L2 \in Nat /\ src \in [0..L2 -> Node] /\ WellFormed(src)
      /\ L2 > L1 =>
           /\ na \in [1..L2-L1 -> Addr]
           /\ \A i \in 1..L2-L1 : na[i] \notin S /\ na[i] /= NullAddr
           /\ \A i, k \in 1..L2-L1 : na[i] = na[k] => i = k
      /\ l' = [i \in 0..L2 |->
                 [addr |-> IF i = L2 THEN src[i].addr
                           ELSE IF i < L1 THEN l[i].addr
                           ELSE na[i-L1+1],
                  val  |-> src[i].val]]
      /\ result' = None
      /\ _LenL(l') = L2
  BY AssignFacts
<1>0. /\ _Addrs(l) \subseteq S
      /\ L1 = _LenL(l) /\ L2 = _LenL(src)
  OBVIOUS
<1>. HIDE DEF L1, L2, S, na
(* Address of each node of l', and where it comes from. *)
<1>2. ASSUME NEW i \in 0..L2
      PROVE  /\ i = L2 => l'[i].addr = NullAddr
             /\ i < L1 /\ i < L2 => l'[i].addr = l[i].addr
             /\ i >= L1 /\ i < L2 =>
                  /\ L2 > L1 /\ i-L1+1 \in 1..L2-L1
                  /\ l'[i].addr = na[i-L1+1]
             /\ l'[i].addr \in Addr
             /\ l'[i].val = src[i].val
  <2>1. l'[i] = [addr |-> IF i = L2 THEN src[i].addr
                          ELSE IF i < L1 THEN l[i].addr
                          ELSE na[i-L1+1],
                 val  |-> src[i].val]
    BY <1>1, <1>2
  <2>2. i = L2 => l'[i].addr = NullAddr
    BY <1>0, <1>1, <2>1, ListNull
  <2>3. i < L1 /\ i < L2 => l'[i].addr = l[i].addr
    BY <2>1
  <2>4. i >= L1 /\ i < L2 =>
          /\ L2 > L1 /\ i-L1+1 \in 1..L2-L1
          /\ l'[i].addr = na[i-L1+1]
    BY <1>1, <1>2, <2>1
  <2>5. l'[i].addr \in Addr
    <3>1. CASE i = L2
      BY <1>1, <1>2, <2>1, <3>1 DEF Node
    <3>2. CASE i < L1 /\ i /= L2
      BY <1>1, <1>2, <2>1, <3>2 DEF Node
    <3>3. CASE i >= L1 /\ i /= L2
      BY <1>1, <1>2, <2>4, <3>3
    <3>. QED BY <1>1, <1>2, <3>1, <3>2, <3>3
  <2>6. l'[i].val = src[i].val
    BY <2>1
  <2>. QED BY <2>2, <2>3, <2>4, <2>5, <2>6
<1>3. l' \in [0..L2 -> Node]
  BY <1>1, <1>2 DEF Node
<1>4. TypeOK'
  BY <1>1, <1>3, ListIff DEF TypeOK
<1>5. l'[L2] = _EndNode
  <2>1. src[L2] = _EndNode
    BY <1>0, <1>1, ListShape DEF WellFormed
  <2>2. l'[L2] = [addr |-> src[L2].addr, val |-> src[L2].val]
    BY <1>1
  <2>. QED BY <2>1, <2>2 DEF _EndNode
<1>6. ASSUME NEW i \in 0..L2-1 PROVE l'[i].addr /= NullAddr
  <2>1. CASE i < L1
    <3>1. i \in 0..L1 /\ i /= L1
      BY <1>1, <2>1
    <3>. QED BY <1>0, <1>1, <1>2, <2>1, <3>1, C2_Null
  <2>2. CASE i >= L1
    BY <1>1, <1>2, <2>2
  <2>. QED BY <1>1, <2>1, <2>2
<1>7. ASSUME NEW i \in 0..L2, NEW k \in 0..L2, l'[i].addr = l'[k].addr
      PROVE  i = k
  <2>1. CASE i = L2 \/ k = L2
    BY <1>1, <1>2, <1>6, <1>7, <2>1
  <2>2. CASE i < L1 /\ k < L1 /\ i < L2 /\ k < L2
    <3>1. l[i].addr = l[k].addr /\ i \in DOMAIN l /\ k \in DOMAIN l
      BY <1>1, <1>2, <1>7, <2>2
    <3>. QED BY <3>1 DEF CorrectState, WellFormed
  <2>3. CASE i < L1 /\ k >= L1 /\ i < L2 /\ k < L2
    <3>0. l'[i].addr = l[i].addr /\ i \in 0.._LenL(l)
      BY <1>0, <1>1, <1>2, <2>3
    <3>1. l'[i].addr \in _Addrs(l)
      BY <3>0, C3_Addrs
    <3>. QED BY <1>0, <1>1, <1>2, <1>7, <2>3, <3>1
  <2>4. CASE i >= L1 /\ k < L1 /\ i < L2 /\ k < L2
    <3>0. l'[k].addr = l[k].addr /\ k \in 0.._LenL(l)
      BY <1>0, <1>1, <1>2, <2>4
    <3>1. l'[k].addr \in _Addrs(l)
      BY <3>0, C3_Addrs
    <3>. QED BY <1>0, <1>1, <1>2, <1>7, <2>4, <3>1
  <2>5. CASE i >= L1 /\ k >= L1 /\ i < L2 /\ k < L2
    BY <1>1, <1>2, <1>7, <2>5
  <2>. QED BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5
<1>8. WellFormed(l')
  BY <1>1, <1>3, <1>5, <1>6, <1>7 DEF WellFormed
<1>. QED BY <1>4, <1>8 DEF CorrectState

(* Explicit form of SetValue. Relink does not apply because a value changes,
   so SetValueCorrect is proved directly; this lemma is also reused by
   SetValueDefCorrect. *)
LEMMA SetValueFacts ==
  ASSUME CorrectState, NEW addr \in Addr, NEW v \in Value, SetValue(addr, v)
  PROVE  LET j == _IndexOf(l, addr) IN
         /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ j \in 0.._LenL(l)-1 /\ l[j].addr = addr
         /\ l' = [i \in 0.._LenL(l) |->
                    IF i = j THEN [addr |-> addr, val |-> v] ELSE l[i]]
         /\ result' = None
         /\ _LenL(l') = _LenL(l)
<1>. DEFINE j == _IndexOf(l, addr)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. j \in 0.._LenL(l)-1 /\ l[j].addr = addr
  BY C4_IndexOf, C5_NotEnd DEF SetValue
<1>3. l' = [l EXCEPT ![j].val = v] /\ result' = None
  BY DEF SetValue
<1>4. l' = [i \in 0.._LenL(l) |->
              IF i = j THEN [addr |-> addr, val |-> v] ELSE l[i]]
  BY <1>1, <1>2, <1>3 DEF Node
<1>5. _LenL(l') = _LenL(l)
  BY <1>1, <1>4, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA SetValueCorrect ==
  ASSUME CorrectState, NEW addr \in Addr, NEW v \in Value, SetValue(addr, v)
  PROVE  CorrectState'
<1>. DEFINE L == _LenL(l)
            j == _IndexOf(l, addr)
<1>1. /\ L \in Nat /\ l \in [0..L -> Node]
      /\ j \in 0..L-1 /\ l[j].addr = addr
      /\ l' = [i \in 0..L |-> IF i = j THEN [addr |-> addr, val |-> v] ELSE l[i]]
      /\ result' = None
      /\ _LenL(l') = L
  BY SetValueFacts
<1>2. \A i \in 0..L : l'[i].addr = l[i].addr
  BY <1>1
<1>3. l' \in [0..L -> Node]
  BY <1>1 DEF Node
<1>4. TypeOK'
  BY <1>1, <1>3, ListIff DEF TypeOK
<1>5. l'[L] = _EndNode
  BY <1>1 DEF CorrectState, WellFormed
<1>6. \A i \in 0..L-1 : l'[i].addr /= NullAddr
  BY <1>1, <1>2 DEF CorrectState, WellFormed
<1>7. \A i, k \in 0..L : l'[i].addr = l'[k].addr => i = k
  BY <1>1, <1>2, C1_Shape DEF CorrectState, WellFormed
<1>8. WellFormed(l')
  BY <1>1, <1>3, <1>5, <1>6, <1>7 DEF WellFormed
<1>. QED BY <1>4, <1>8 DEF CorrectState

(* Explicit form of SpliceAfter, reused by SpliceAfterCorrect,
   SpliceAfterDefCorrect and NewNodesFreshCorrect. *)
LEMMA SpliceAfterFacts ==
  ASSUME CorrectState, NEW addr \in Addr, NEW src \in List,
         NEW begin \in Addr, NEW end \in Addr, SpliceAfter(addr, src, begin, end)
  PROVE  LET L1 == _LenL(l)
             LS == _LenL(src)
             j  == _IndexOf(l, addr)
             b  == _IndexOf(src, begin)
             e  == _IndexOf(src, end)
             D  == e-b-1
         IN  /\ L1 \in Nat /\ l \in [0..L1 -> Node]
             /\ LS \in Nat /\ src \in [0..LS -> Node]
             /\ j \in 0..L1-1
             /\ b \in 0..LS /\ e \in 0..LS /\ b < e /\ D \in Nat
             /\ \A k \in b+1..e-1 : src[k].addr \notin _Addrs(l)
             /\ \A k, m \in 0..LS : src[k].addr = src[m].addr => k = m
             /\ l' = [i \in 0..L1+D |->
                        IF i <= j THEN l[i]
                        ELSE IF i <= j+D THEN src[i-j+b]
                        ELSE l[i-D]]
             /\ result' = None
             /\ _LenL(l') = L1+D
<1>. DEFINE L1 == _LenL(l)
            LS == _LenL(src)
            j  == _IndexOf(l, addr)
            b  == _IndexOf(src, begin)
            e  == _IndexOf(src, end)
            D  == e-b-1
<1>1. L1 \in Nat /\ l \in [0..L1 -> Node]
  BY C1_Shape
<1>2. /\ LS \in Nat /\ src \in [0..LS -> Node] /\ DOMAIN src = 0..LS
      /\ WellFormed(src)
      /\ _Addrs(src) \intersect _Addrs(l) = {NullAddr}
  BY ListShape DEF SpliceAfter
<1>3. j \in 0..L1-1
  BY C5_NotEnd DEF SpliceAfter, End
<1>4. b \in 0..LS /\ e \in 0..LS /\ b < e /\ D \in Nat
  <2>1. begin \in _Addrs(src) /\ end \in _Addrs(src) /\ b < e
    BY DEF SpliceAfter
  <2>. QED BY <1>2, <2>1, ListIndexOf
<1>5. ASSUME NEW k \in b+1..e-1 PROVE src[k].addr \notin _Addrs(l)
  <2>1. k \in 0..LS /\ k /= LS
    BY <1>2, <1>4
  <2>2. src[k].addr /= NullAddr
    BY <1>2, <2>1, ListNull
  <2>3. src[k].addr \in _Addrs(src)
    BY <1>2, <2>1, ListAddrs
  <2>. QED BY <1>2, <2>2, <2>3
<1>6. \A k, m \in 0..LS : src[k].addr = src[m].addr => k = m
  BY <1>2 DEF WellFormed
<1>7. /\ l' = [i \in 0..L1+D |->
                 IF i <= j THEN l[i]
                 ELSE IF i <= j+D THEN src[i-j+b]
                 ELSE l[i-D]]
      /\ result' = None
  BY DEF SpliceAfter
<1>8. _LenL(l') = L1+D
  BY <1>1, <1>4, <1>7, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8

(* The spliced nodes play the role of fresh nodes in Relink: their
   addresses are pairwise distinct and disjoint from those of l. *)
LEMMA SpliceAfterCorrect ==
  ASSUME CorrectState, NEW addr \in Addr, NEW src \in List,
         NEW begin \in Addr, NEW end \in Addr, SpliceAfter(addr, src, begin, end)
  PROVE  CorrectState'
<1>. DEFINE L1 == _LenL(l)
            LS == _LenL(src)
            j  == _IndexOf(l, addr)
            b  == _IndexOf(src, begin)
            e  == _IndexOf(src, end)
            D  == e-b-1
            Fr == (j+1)..(j+D)
            sigma == [i \in (0..L1+D) \ Fr |-> IF i <= j THEN i ELSE i-D]
<1>1. /\ L1 \in Nat /\ l \in [0..L1 -> Node]
      /\ LS \in Nat /\ src \in [0..LS -> Node]
      /\ j \in 0..L1-1
      /\ b \in 0..LS /\ e \in 0..LS /\ b < e /\ D \in Nat
      /\ \A k \in b+1..e-1 : src[k].addr \notin _Addrs(l)
      /\ \A k, m \in 0..LS : src[k].addr = src[m].addr => k = m
      /\ l' = [i \in 0..L1+D |->
                 IF i <= j THEN l[i]
                 ELSE IF i <= j+D THEN src[i-j+b]
                 ELSE l[i-D]]
      /\ result' = None
  BY SpliceAfterFacts
<1>2. \A i \in Fr : i-j+b \in b+1..e-1 /\ l'[i] = src[i-j+b]
  BY <1>1
<1>3. /\ L1+D \in Nat
      /\ Fr \in SUBSET (0..L1+D) /\ L1+D \notin Fr
      /\ sigma \in [(0..L1+D) \ Fr -> 0..L1]
      /\ \A i, k \in (0..L1+D) \ Fr : sigma[i] = sigma[k] => i = k
      /\ sigma[L1+D] = L1
      /\ \A i \in (0..L1+D) \ Fr : l'[i] = l[sigma[i]]
      /\ result' \in Addr \union Value \union {None}
  BY <1>1
<1>4. l' \in [0..L1+D -> Node]
  BY <1>1
<1>5. \A i \in Fr : l'[i].addr \notin _Addrs(l)
  BY <1>1, <1>2
<1>6. \A i, k \in Fr : l'[i].addr = l'[k].addr => i = k
  BY <1>1, <1>2
<1>. HIDE DEF sigma, Fr, D
<1>. QED BY <1>3, <1>4, <1>5, <1>6, Relink


-----------------------------------------------------------------------------
(* E. CorrectState is a state invariant *)

LEMMA NextCorrect ==
  ASSUME CorrectState, Next
  PROVE  CorrectState'
BY PushFrontCorrect, InsertAfterCorrect, InsertRangeAfterCorrect,
   PushRangeFrontCorrect, EraseAfterCorrect, EraseRangeAfterCorrect,
   PopFrontCorrect, ReverseCorrect, ClearCorrect, StealCorrect, AssignCorrect,
   SetValueCorrect, SpliceAfterCorrect
   DEF Next

THEOREM InvCorrectState == Spec => []CorrectState
BY InitCorrect, NextCorrect, UnchangedCorrect, PTL DEF Spec


-----------------------------------------------------------------------------
(* F. Explicit form of each action under CorrectState, reused by the
   step-invariant proofs. *)

LEMMA NodesOf ==
  ASSUME CorrectState, NEW k \in 0.._LenL(l)
  PROVE  l[k] \in _Nodes(l)
BY C1_Shape DEF _Nodes, _Range

LEMMA PushFrontFacts ==
  ASSUME CorrectState, NEW v \in Value, PushFront(v)
  PROVE  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
         /\ l' = [i \in 0.._LenL(l)+1 |->
                    IF i = 0 THEN [addr |-> _NewAddr(l), val |-> v] ELSE l[i-1]]
         /\ result' = _NewAddr(l)
         /\ _LenL(l') = _LenL(l)+1
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
  BY C6_NewAddr DEF PushFront
<1>3. /\ l' = [i \in 0.._LenL(l)+1 |->
                 IF i = 0 THEN [addr |-> _NewAddr(l), val |-> v] ELSE l[i-1]]
      /\ result' = _NewAddr(l)
  BY DEF PushFront
<1>4. _LenL(l') = _LenL(l)+1
  BY <1>1, <1>3, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA InsertAfterFacts ==
  ASSUME CorrectState, NEW addr \in Addr, NEW v \in Value, InsertAfter(addr, v)
  PROVE  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ _IndexOf(l, addr) \in 0.._LenL(l)-1
         /\ _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
         /\ l' = [i \in 0.._LenL(l)+1 |->
                    IF i <= _IndexOf(l, addr) THEN l[i]
                    ELSE IF i = _IndexOf(l, addr)+1
                         THEN [addr |-> _NewAddr(l), val |-> v]
                         ELSE l[i-1]]
         /\ result' = _NewAddr(l)
         /\ _LenL(l') = _LenL(l)+1
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. _IndexOf(l, addr) \in 0.._LenL(l)-1
  BY C5_NotEnd DEF InsertAfter, End
<1>3. _NewAddr(l) \in Addr /\ _NewAddr(l) \notin _Addrs(l)
  BY C6_NewAddr DEF InsertAfter
<1>4. /\ l' = [i \in 0.._LenL(l)+1 |->
                 IF i <= _IndexOf(l, addr) THEN l[i]
                 ELSE IF i = _IndexOf(l, addr)+1
                      THEN [addr |-> _NewAddr(l), val |-> v]
                      ELSE l[i-1]]
      /\ result' = _NewAddr(l)
  BY DEF InsertAfter
<1>5. _LenL(l') = _LenL(l)+1
  BY <1>1, <1>4, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA InsertRangeAfterFacts ==
  ASSUME CorrectState, NEW addr \in Addr, NEW seqVals \in Seq(Value),
         InsertRangeAfter(addr, seqVals)
  PROVE  LET N == Len(seqVals)
             j == _IndexOf(l, addr)
             na == _NewAddrs(l, N)
         IN  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node] /\ N \in Nat
             /\ j \in 0.._LenL(l)-1 /\ l[j].addr = addr
             /\ na \in [1..N -> Addr]
             /\ \A i \in 1..N : na[i] \notin _Addrs(l)
             /\ \A i, k \in 1..N : na[i] = na[k] => i = k
             /\ l' = [i \in 0.._LenL(l)+N |->
                        IF i <= j THEN l[i]
                        ELSE IF i <= j+N THEN [addr |-> na[i-j], val |-> seqVals[i-j]]
                        ELSE l[i-N]]
             /\ result' = IF N = 0 THEN addr ELSE na[N]
             /\ _LenL(l') = _LenL(l)+N
<1>. DEFINE N == Len(seqVals)
            j == _IndexOf(l, addr)
            na == _NewAddrs(l, N)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node] /\ N \in Nat
  BY C1_Shape
<1>2. j \in 0.._LenL(l)-1 /\ l[j].addr = addr
  BY C4_IndexOf, C5_NotEnd DEF InsertRangeAfter, End
<1>3. /\ na \in [1..N -> Addr]
      /\ \A i \in 1..N : na[i] \notin _Addrs(l)
      /\ \A i, k \in 1..N : na[i] = na[k] => i = k
  BY <1>1, C7_NewAddrs DEF InsertRangeAfter
<1>4. /\ l' = [i \in 0.._LenL(l)+N |->
                 IF i <= j THEN l[i]
                 ELSE IF i <= j+N THEN [addr |-> na[i-j], val |-> seqVals[i-j]]
                 ELSE l[i-N]]
      /\ result' = IF na = <<>> THEN addr ELSE _Last(na)
  BY DEF InsertRangeAfter
<1>5. result' = IF N = 0 THEN addr ELSE na[N]
  BY <1>1, <1>3, <1>4, SeqOfFun
<1>6. _LenL(l') = _LenL(l)+N
  BY <1>1, <1>4, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6

LEMMA PushRangeFrontFacts ==
  ASSUME CorrectState, NEW seqVals \in Seq(Value), PushRangeFront(seqVals)
  PROVE  LET N == Len(seqVals)
             na == _NewAddrs(l, N)
         IN  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node] /\ N \in Nat
             /\ na \in [1..N -> Addr]
             /\ \A i \in 1..N : na[i] \notin _Addrs(l)
             /\ \A i, k \in 1..N : na[i] = na[k] => i = k
             /\ l' = [i \in 0.._LenL(l)+N |->
                        IF i < N THEN [addr |-> na[i+1], val |-> seqVals[i+1]]
                        ELSE l[i-N]]
             /\ result' = IF N = 0 THEN Begin(l) ELSE na[N]
             /\ _LenL(l') = _LenL(l)+N
<1>. DEFINE N == Len(seqVals)
            na == _NewAddrs(l, N)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node] /\ N \in Nat
  BY C1_Shape
<1>3. /\ na \in [1..N -> Addr]
      /\ \A i \in 1..N : na[i] \notin _Addrs(l)
      /\ \A i, k \in 1..N : na[i] = na[k] => i = k
  BY <1>1, C7_NewAddrs DEF PushRangeFront
<1>4. /\ l' = [i \in 0.._LenL(l)+N |->
                 IF i < N THEN [addr |-> na[i+1], val |-> seqVals[i+1]]
                 ELSE l[i-N]]
      /\ result' = IF na = <<>> THEN Begin(l) ELSE _Last(na)
  BY DEF PushRangeFront
<1>5. result' = IF N = 0 THEN Begin(l) ELSE na[N]
  BY <1>1, <1>3, <1>4, SeqOfFun
<1>6. _LenL(l') = _LenL(l)+N
  BY <1>1, <1>4, LenLPrime
<1>. QED BY <1>1, <1>3, <1>4, <1>5, <1>6

LEMMA EraseAfterFacts ==
  ASSUME CorrectState, NEW addr \in Addr, EraseAfter(addr)
  PROVE  LET j == _IndexOf(l, addr) IN
         /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ j \in 0.._LenL(l)-1
         /\ j = _LenL(l)-1 => l' = l
         /\ j /= _LenL(l)-1 =>
              /\ l' = [i \in 0.._LenL(l)-1 |-> IF i <= j THEN l[i] ELSE l[i+1]]
              /\ _LenL(l') = _LenL(l)-1
         /\ result' = l'[j+1].addr
<1>. DEFINE j == _IndexOf(l, addr)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. j \in 0.._LenL(l)-1
  BY C5_NotEnd DEF EraseAfter, End
<1>3. /\ j = _LenL(l)-1 => l' = l
      /\ j /= _LenL(l)-1 =>
           l' = [i \in 0.._LenL(l)-1 |-> IF i <= j THEN l[i] ELSE l[i+1]]
      /\ result' = l'[j+1].addr
  BY DEF EraseAfter
<1>4. j /= _LenL(l)-1 => _LenL(l') = _LenL(l)-1
  BY <1>1, <1>3, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA EraseRangeAfterFacts ==
  ASSUME CorrectState, NEW begin \in Addr, NEW end \in Addr,
         EraseRangeAfter(begin, end)
  PROVE  LET b == _IndexOf(l, begin)
             e == _IndexOf(l, end)
         IN  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
             /\ b \in 0.._LenL(l) /\ e \in 0.._LenL(l) /\ b < e
             /\ l' = [i \in 0.._LenL(l)-(e-b-1) |->
                        IF i <= b THEN l[i] ELSE l[i+(e-b-1)]]
             /\ result' = end
             /\ _LenL(l') = _LenL(l)-(e-b-1)
<1>. DEFINE b == _IndexOf(l, begin)
            e == _IndexOf(l, end)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. b \in 0.._LenL(l) /\ e \in 0.._LenL(l) /\ b < e
  BY C4_IndexOf DEF EraseRangeAfter
<1>3. /\ l' = [i \in 0.._LenL(l)-(e-b-1) |-> IF i <= b THEN l[i] ELSE l[i+(e-b-1)]]
      /\ result' = end
  BY DEF EraseRangeAfter
<1>4. _LenL(l') = _LenL(l)-(e-b-1)
  BY <1>1, <1>2, <1>3, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3, <1>4

LEMMA PopFrontFacts ==
  ASSUME CorrectState, PopFront
  PROVE  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ _LenL(l) = 0 => l' = l /\ result' = None
         /\ _LenL(l) /= 0 =>
              /\ l' = [i \in 0.._LenL(l)-1 |-> l[i+1]]
              /\ result' = l[0].val
              /\ _LenL(l') = _LenL(l)-1
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. /\ _LenL(l) = 0 => l' = l /\ result' = None
      /\ _LenL(l) /= 0 => l' = [i \in 0.._LenL(l)-1 |-> l[i+1]] /\ result' = l[0].val
  BY DEF PopFront, Empty
<1>3. _LenL(l) /= 0 => _LenL(l') = _LenL(l)-1
  BY <1>1, <1>2, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3

LEMMA ReverseFacts ==
  ASSUME CorrectState, Reverse
  PROVE  /\ _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
         /\ l' = [i \in 0.._LenL(l) |->
                    IF i = _LenL(l) THEN l[i] ELSE l[_LenL(l)-1-i]]
         /\ result' = None
         /\ _LenL(l') = _LenL(l)
<1>1. _LenL(l) \in Nat /\ l \in [0.._LenL(l) -> Node]
  BY C1_Shape
<1>2. /\ l' = [i \in 0.._LenL(l) |-> IF i = _LenL(l) THEN l[i] ELSE l[_LenL(l)-1-i]]
      /\ result' = None
  BY DEF Reverse
<1>3. _LenL(l') = _LenL(l)
  BY <1>1, <1>2, LenLPrime
<1>. QED BY <1>1, <1>2, <1>3

LEMMA ClearFacts ==
  ASSUME Clear
  PROVE  /\ l' = [i \in 0..0 |-> _EndNode]
         /\ result' = None
         /\ _LenL(l') = 0
<1>1. l' = [i \in 0..0 |-> _EndNode] /\ result' = None
  BY DEF Clear
<1>. QED BY <1>1, LenLPrime


-----------------------------------------------------------------------------
(* G. Step invariants (proofs.md, section 4) *)

LEMMA PushFrontNotEmptyCorrect ==
  ASSUME CorrectState
  PROVE  PushFrontNotEmptyStep
BY PushFrontFacts DEF PushFrontNotEmptyStep, Empty

LEMMA PushFrontDefCorrect ==
  ASSUME CorrectState
  PROVE  PushFrontDefStep
<1>. USE DEF PushFrontDefStep
<1>1. TAKE v \in Value
<1>2. HAVE PushFront(v)
<1>. QED BY <1>2, PushFrontFacts


LEMMA InsertAfterDefCorrect ==
  ASSUME CorrectState
  PROVE  InsertAfterDefStep
<1>. USE DEF InsertAfterDefStep
<1>1. TAKE addr \in Addr, v \in Value
<1>2. HAVE InsertAfter(addr, v)
<1>. QED BY <1>2, InsertAfterFacts

LEMMA InsertRangeAfterDefCorrect ==
  ASSUME CorrectState
  PROVE  InsertRangeAfterDefStep
<1>. USE DEF InsertRangeAfterDefStep
<1>1. TAKE addr \in Addr, seqVals \in Seq(Value)
<1>2. HAVE InsertRangeAfter(addr, seqVals)
<1>. QED BY <1>2, InsertRangeAfterFacts

LEMMA PushRangeFrontDefCorrect ==
  ASSUME CorrectState
  PROVE  PushRangeFrontDefStep
<1>. USE DEF PushRangeFrontDefStep
<1>1. TAKE seqVals \in Seq(Value)
<1>2. HAVE PushRangeFront(seqVals)
<1>. QED BY <1>2, PushRangeFrontFacts

LEMMA EraseAfterDefCorrect ==
  ASSUME CorrectState
  PROVE  EraseAfterDefStep
<1>. USE DEF EraseAfterDefStep
<1>1. TAKE addr \in Addr
<1>2. HAVE EraseAfter(addr)
<1>. QED BY <1>2, EraseAfterFacts

LEMMA EraseRangeAfterDefCorrect ==
  ASSUME CorrectState
  PROVE  EraseRangeAfterDefStep
<1>. USE DEF EraseRangeAfterDefStep
<1>1. TAKE begin, end \in Addr
<1>2. HAVE EraseRangeAfter(begin, end)
<1>. QED BY <1>2, EraseRangeAfterFacts

LEMMA PopFrontDefCorrect ==
  ASSUME CorrectState
  PROVE  PopFrontDefStep
<1>. USE DEF PopFrontDefStep
<1>2. HAVE PopFront
<1>. QED BY <1>2, PopFrontFacts

LEMMA ReverseDefCorrect ==
  ASSUME CorrectState
  PROVE  ReverseDefStep
<1>. USE DEF ReverseDefStep
<1>2. HAVE Reverse
<1>. QED BY <1>2, ReverseFacts

LEMMA ClearDefCorrect ==
  ASSUME CorrectState
  PROVE  ClearDefStep
<1>. USE DEF ClearDefStep
<1>2. HAVE Clear
<1>. QED BY <1>2, ClearFacts DEF Empty

LEMMA StealDefCorrect ==
  ASSUME CorrectState
  PROVE  StealDefStep
BY DEF StealDefStep, Steal

LEMMA AssignDefCorrect ==
  ASSUME CorrectState
  PROVE  AssignDefStep
<1>. USE DEF AssignDefStep
<1>1. TAKE src \in List
<1>2. HAVE Assign(src)
<1>. QED BY <1>2, AssignFacts

LEMMA SetValueDefCorrect ==
  ASSUME CorrectState
  PROVE  SetValueDefStep
<1>. USE DEF SetValueDefStep
<1>1. TAKE addr \in Addr, v \in Value
<1>2. HAVE SetValue(addr, v)
<1>. QED BY <1>2, SetValueFacts

LEMMA SpliceAfterDefCorrect ==
  ASSUME CorrectState
  PROVE  SpliceAfterDefStep
<1>. USE DEF SpliceAfterDefStep
<1>1. TAKE addr, begin, end \in Addr, src \in List
<1>2. HAVE SpliceAfter(addr, src, begin, end)
<1>. QED BY <1>2, SpliceAfterFacts

(* proofs.md 4.3: Clear and Steal need the end-node conjunct of WellFormed.
   Assign and SetValue steps are excluded by the antecedent of
   NewNodesFreshStep. *)
LEMMA NewNodesFreshCorrect ==
  ASSUME CorrectState, [Next]_vars
  PROVE  NewNodesFreshStep
<1>. USE DEF NewNodesFreshStep
<1>. SUFFICES ASSUME ~ (\E src \in List : Assign(src)),
                     ~ (\E addr \in Addr, v \in Value : SetValue(addr, v)),
                     NEW j \in DOMAIN l', l'[j] \notin _Nodes(l)
              PROVE  l'[j].addr \notin _Addrs(l)
  OBVIOUS
<1>0. _LenL(l) \in Nat /\ DOMAIN l = 0.._LenL(l)
  BY C1_Shape
<1>1. CASE UNCHANGED vars
  BY <1>0, <1>1, NodesOf DEF vars
<1>2. ASSUME NEW v \in Value, PushFront(v)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>2, PushFrontFacts, NodesOf
<1>3. ASSUME NEW addr \in Addr, NEW v \in Value, InsertAfter(addr, v)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>3, InsertAfterFacts, NodesOf
<1>4. ASSUME NEW addr \in Addr, NEW seqVals \in Seq(Value), InsertRangeAfter(addr, seqVals)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>4, InsertRangeAfterFacts, NodesOf
<1>5. ASSUME NEW seqVals \in Seq(Value), PushRangeFront(seqVals)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>5, PushRangeFrontFacts, NodesOf
<1>6. ASSUME NEW addr \in Addr, EraseAfter(addr)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>6, EraseAfterFacts, NodesOf
<1>7. ASSUME NEW begin \in Addr, NEW end \in Addr, EraseRangeAfter(begin, end)
      PROVE  l'[j].addr \notin _Addrs(l)
  BY <1>7, EraseRangeAfterFacts, NodesOf
<1>8. CASE PopFront
  BY <1>8, PopFrontFacts, NodesOf
<1>9. CASE Reverse
  BY <1>9, ReverseFacts, NodesOf
<1>10. CASE Clear
  BY <1>0, <1>10, ClearFacts, NodesOf DEF CorrectState, WellFormed
<1>11. ASSUME NEW src \in List, Steal(src)
       PROVE  l'[j].addr \notin _Addrs(l)
  <2>1. l' = src /\ WellFormed(src) /\ _Addrs(src) \intersect _Addrs(l) = {NullAddr}
    BY <1>11 DEF Steal
  <2>2. j \in 0.._LenL(src)
    BY <2>1, ListShape
  <2>3. CASE j = _LenL(src)
    <3>1. l'[j] = l[_LenL(l)]
      BY <2>1, <2>3 DEF CorrectState, WellFormed
    <3>. QED BY <1>0, <3>1, NodesOf
  <2>4. CASE j /= _LenL(src)
    <3>1. src[j].addr /= NullAddr
      BY <2>1, <2>2, <2>4, ListNull
    <3>2. src[j].addr \in _Addrs(src)
      BY <2>1, <2>2, ListAddrs
    <3>. QED BY <2>1, <3>1, <3>2
  <2>. QED BY <2>3, <2>4
<1>12. ASSUME NEW addr \in Addr, NEW src \in List, NEW begin \in Addr, NEW end \in Addr,
              SpliceAfter(addr, src, begin, end)
       PROVE  l'[j].addr \notin _Addrs(l)
  <2>. DEFINE L1  == _LenL(l)
              Idx == _IndexOf(l, addr)
              sb  == _IndexOf(src, begin)
              se  == _IndexOf(src, end)
              D   == se-sb-1
  <2>1. /\ L1 \in Nat /\ l \in [0..L1 -> Node]
        /\ Idx \in 0..L1-1
        /\ _LenL(src) \in Nat
        /\ sb \in 0.._LenL(src) /\ se \in 0.._LenL(src) /\ sb < se /\ D \in Nat
        /\ \A k \in sb+1..se-1 : src[k].addr \notin _Addrs(l)
        /\ l' = [i \in 0..L1+D |->
                   IF i <= Idx THEN l[i]
                   ELSE IF i <= Idx+D THEN src[i-Idx+sb]
                   ELSE l[i-D]]
    BY <1>12, SpliceAfterFacts
  <2>2. CASE j \in Idx+1..Idx+D
    <3>1. j-Idx+sb \in sb+1..se-1
      BY <2>1, <2>2 DEF D
    <3>2. l'[j] = src[j-Idx+sb]
      BY <2>1, <2>2
    <3>. QED BY <2>1, <3>1, <3>2
  <2>3. CASE j \notin Idx+1..Idx+D
    <3>. DEFINE w == IF j <= Idx THEN j ELSE j-D
    <3>1. w \in 0..L1 /\ l'[j] = l[w]
      BY <2>1, <2>3
    <3>. QED BY <3>1, NodesOf
  <2>. QED BY <2>2, <2>3
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11,
            <1>12
         DEF Next

LEMMA DoNotLoseNodesCorrect ==
  ASSUME CorrectState
  PROVE  InsertPushReverseDoNotLoseNodesStep
<1>. USE DEF InsertPushReverseDoNotLoseNodesStep
<1>0. _LenL(l) \in Nat /\ DOMAIN l = 0.._LenL(l)
  BY C1_Shape
<1>1. ASSUME NEW addr \in Addr, NEW v \in Value, InsertAfter(addr, v),
             NEW i \in DOMAIN l
      PROVE  \E j \in DOMAIN l' : l'[j] = l[i]
  <2>. DEFINE w == IF i <= _IndexOf(l, addr) THEN i ELSE i+1
  <2>1. w \in DOMAIN l' /\ l'[w] = l[i]
    BY <1>0, <1>1, InsertAfterFacts
  <2>. QED BY <2>1
<1>2. ASSUME NEW addr \in Addr, NEW seqVals \in Seq(Value), InsertRangeAfter(addr, seqVals),
             NEW i \in DOMAIN l
      PROVE  \E j \in DOMAIN l' : l'[j] = l[i]
  <2>. DEFINE w == IF i <= _IndexOf(l, addr) THEN i ELSE i+Len(seqVals)
  <2>1. w \in DOMAIN l' /\ l'[w] = l[i]
    BY <1>0, <1>2, InsertRangeAfterFacts
  <2>. QED BY <2>1
<1>3. ASSUME NEW v \in Value, PushFront(v), NEW i \in DOMAIN l
      PROVE  \E j \in DOMAIN l' : l'[j] = l[i]
  <2>1. i+1 \in DOMAIN l' /\ l'[i+1] = l[i]
    BY <1>0, <1>3, PushFrontFacts
  <2>. QED BY <2>1
<1>4. ASSUME NEW seqVals \in Seq(Value), PushRangeFront(seqVals), NEW i \in DOMAIN l
      PROVE  \E j \in DOMAIN l' : l'[j] = l[i]
  <2>. DEFINE w == i+Len(seqVals)
  <2>1. w \in DOMAIN l' /\ l'[w] = l[i]
    BY <1>0, <1>4, PushRangeFrontFacts
  <2>. QED BY <2>1
<1>5. ASSUME Reverse, NEW i \in DOMAIN l
      PROVE  \E j \in DOMAIN l' : l'[j] = l[i]
  <2>. DEFINE w == IF i = _LenL(l) THEN i ELSE _LenL(l)-1-i
  <2>1. w \in DOMAIN l' /\ l'[w] = l[i]
    BY <1>0, <1>5, ReverseFacts
  <2>. QED BY <2>1
<1>. QED BY <1>1, <1>2, <1>3, <1>4, <1>5

LEMMA DoNotGainNodesCorrect ==
  ASSUME CorrectState
  PROVE  ErasePopReverseDoNotGainNodesStep
<1>. USE DEF ErasePopReverseDoNotGainNodesStep
<1>0. _LenL(l) \in Nat /\ DOMAIN l = 0.._LenL(l)
  BY C1_Shape
<1>1. ASSUME NEW addr \in Addr, EraseAfter(addr), NEW j \in DOMAIN l'
      PROVE  \E i \in DOMAIN l : l[i] = l'[j]
  <2>. DEFINE idx == _IndexOf(l, addr)
              w == IF idx = _LenL(l)-1 \/ j <= idx THEN j ELSE j+1
  <2>1. w \in DOMAIN l /\ l[w] = l'[j]
    BY <1>0, <1>1, EraseAfterFacts
  <2>. QED BY <2>1
<1>2. ASSUME NEW begin \in Addr, NEW end \in Addr, EraseRangeAfter(begin, end),
             NEW j \in DOMAIN l'
      PROVE  \E i \in DOMAIN l : l[i] = l'[j]
  <2>. DEFINE b == _IndexOf(l, begin)
              e == _IndexOf(l, end)
              w == IF j <= b THEN j ELSE j+(e-b-1)
  <2>1. w \in DOMAIN l /\ l[w] = l'[j]
    BY <1>0, <1>2, EraseRangeAfterFacts
  <2>. QED BY <2>1
<1>3. ASSUME PopFront, NEW j \in DOMAIN l'
      PROVE  \E i \in DOMAIN l : l[i] = l'[j]
  <2>. DEFINE w == IF _LenL(l) = 0 THEN j ELSE j+1
  <2>1. w \in DOMAIN l /\ l[w] = l'[j]
    BY <1>0, <1>3, PopFrontFacts
  <2>. QED BY <2>1
<1>4. ASSUME Reverse, NEW j \in DOMAIN l'
      PROVE  \E i \in DOMAIN l : l[i] = l'[j]
  <2>. DEFINE w == IF j = _LenL(l) THEN j ELSE _LenL(l)-1-j
  <2>1. w \in DOMAIN l /\ l[w] = l'[j]
    BY <1>0, <1>4, ReverseFacts
  <2>. QED BY <2>1
<1>. QED BY <1>1, <1>2, <1>3, <1>4

-----------------------------------------------------------------------------
(* H. CorrectStep is a step invariant *)

LEMMA StepCorrect ==
  ASSUME CorrectState, [Next]_vars
  PROVE  [CorrectStep]_vars
BY PushFrontNotEmptyCorrect, PushFrontDefCorrect, InsertAfterDefCorrect,
   InsertRangeAfterDefCorrect, PushRangeFrontDefCorrect, EraseAfterDefCorrect,
   EraseRangeAfterDefCorrect, PopFrontDefCorrect, ReverseDefCorrect,
   ClearDefCorrect, StealDefCorrect, AssignDefCorrect, SetValueDefCorrect,
   SpliceAfterDefCorrect, NewNodesFreshCorrect,
   DoNotLoseNodesCorrect, DoNotGainNodesCorrect
   DEF CorrectStep

THEOREM InvCorrectStep == Spec => [][CorrectStep]_vars
BY InvCorrectState, StepCorrect, PTL DEF Spec


-----------------------------------------------------------------------------
(* I. Corollaries: each step property of `sllist` *)

THEOREM PushFrontNotEmptyThm == Spec => [][PushFrontNotEmptyStep]_vars
<1>1. CorrectStep => PushFrontNotEmptyStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM PushFrontDefThm == Spec => [][PushFrontDefStep]_vars
<1>1. CorrectStep => PushFrontDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM InsertAfterDefThm == Spec => [][InsertAfterDefStep]_vars
<1>1. CorrectStep => InsertAfterDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM InsertRangeAfterDefThm == Spec => [][InsertRangeAfterDefStep]_vars
<1>1. CorrectStep => InsertRangeAfterDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM PushRangeFrontDefThm == Spec => [][PushRangeFrontDefStep]_vars
<1>1. CorrectStep => PushRangeFrontDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM EraseAfterDefThm == Spec => [][EraseAfterDefStep]_vars
<1>1. CorrectStep => EraseAfterDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM EraseRangeAfterDefThm == Spec => [][EraseRangeAfterDefStep]_vars
<1>1. CorrectStep => EraseRangeAfterDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM PopFrontDefThm == Spec => [][PopFrontDefStep]_vars
<1>1. CorrectStep => PopFrontDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM ReverseDefThm == Spec => [][ReverseDefStep]_vars
<1>1. CorrectStep => ReverseDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM ClearDefThm == Spec => [][ClearDefStep]_vars
<1>1. CorrectStep => ClearDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM StealDefThm == Spec => [][StealDefStep]_vars
<1>1. CorrectStep => StealDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM AssignDefThm == Spec => [][AssignDefStep]_vars
<1>1. CorrectStep => AssignDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM SetValueDefThm == Spec => [][SetValueDefStep]_vars
<1>1. CorrectStep => SetValueDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM SpliceAfterDefThm == Spec => [][SpliceAfterDefStep]_vars
<1>1. CorrectStep => SpliceAfterDefStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM NewNodesFreshThm == Spec => [][NewNodesFreshStep]_vars
<1>1. CorrectStep => NewNodesFreshStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM InsertPushReverseDoNotLoseNodesThm == Spec => [][InsertPushReverseDoNotLoseNodesStep]_vars
<1>1. CorrectStep => InsertPushReverseDoNotLoseNodesStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL

THEOREM ErasePopReverseDoNotGainNodesThm == Spec => [][ErasePopReverseDoNotGainNodesStep]_vars
<1>1. CorrectStep => ErasePopReverseDoNotGainNodesStep
  BY DEF CorrectStep
<1>. QED BY InvCorrectStep, <1>1, PTL


-----------------------------------------------------------------------------
(* J. Corollaries: EmptyBeginEnd, UnauthorizedOps (proofs.md, section 3) *)

LEMMA EmptyBeginEndCorrect ==
  ASSUME CorrectState
  PROVE  EmptyBeginEnd
<1>1. _LenL(l) \in Nat
  BY C1_Shape
<1>2. _LenL(l) /= 0 => l[0].addr /= NullAddr
  BY <1>1, C2_Null
<1>. QED BY <1>2 DEF EmptyBeginEnd, Empty, Begin, End

(* The index of the node at position k is k. *)
LEMMA IndexOfNode ==
  ASSUME CorrectState, NEW k \in 0.._LenL(l)
  PROVE  _IndexOf(l, l[k].addr) = k
<1>1. l[k].addr \in _Addrs(l)
  BY C3_Addrs
<1>. QED BY <1>1, C4_IndexOf

LEMMA UnauthorizedOpsCorrect ==
  ASSUME CorrectState
  PROVE  UnauthorizedOps
<1>1. \A v \in Value : ~ ENABLED InsertAfter(End(l), v)
  BY ExpandENABLED DEF InsertAfter, End
<1>2. \A seqvals \in Seq(Value) : ~ ENABLED InsertRangeAfter(End(l), seqvals)
  BY ExpandENABLED DEF InsertRangeAfter, End
<1>3. ~ ENABLED EraseAfter(End(l))
  BY ExpandENABLED DEF EraseAfter, End
<1>4. ASSUME NEW i \in 0.._LenL(l), NEW j \in 0.._LenL(l), j <= i
      PROVE  ~ ENABLED EraseRangeAfter(l[i].addr, l[j].addr)
  <2>1. ~ (_IndexOf(l, l[i].addr) < _IndexOf(l, l[j].addr))
    BY <1>4, IndexOfNode, C1_Shape
  <2>. QED BY <2>1, ExpandENABLED DEF EraseRangeAfter
<1>. QED BY <1>1, <1>2, <1>3, <1>4 DEF UnauthorizedOps

THEOREM EmptyBeginEndThm == Spec => []EmptyBeginEnd
BY InvCorrectState, EmptyBeginEndCorrect, PTL

THEOREM UnauthorizedOpsThm == Spec => []UnauthorizedOps
BY InvCorrectState, UnauthorizedOpsCorrect, PTL

=============================================================================
