------------------------------- MODULE main -------------------------------
(***************************************************************************)
(* Singly-linked list specification                                        *)
(*                                                                         *)
(* As a model, the general goal is to allow correct reasoning and have a   *)
(* good explanatory power, while being as simple as possible.              *)
(*                                                                         *)
(* The list is modeled as a sequence of nodes, each one having a value.    *)
(* Nodes are not explicitly linked through pointers/references.  Instead,  *)
(* a node n2 is the successor of a node n1 iff n2 immediately follows n1   *)
(* in the sequence.  In a sense, the sequence models the traversal order   *)
(* of the list.  Note that these sequences are indexed from 0, not from 1  *)
(* as TLA+ sequences are, to be faithful to the majority of programming    *)
(* languages.                                                              *)
(*                                                                         *)
(* We also want to account for the stability of nodes in memory: once      *)
(* created, a node doesn't move, only linking changes.  This stability is  *)
(* an essential feature of a singly-linked list.  We also need node        *)
(* "coordinates" (in a broad sense) for operations such as "insert after"  *)
(* or "erase after".  Indices in the sequences are not good candidates as  *)
(* they change with relinking, since the traversal order then changes.     *)
(* That's why we add to each node an "address", which never changes.       *)
(*                                                                         *)
(* Each list, even an empty one, has an "end" node, which has a null       *)
(* address.  This makes it possible to define node ranges as half-open     *)
(* ranges (i.e.  with the end bound excluded).  This end node is not part  *)
(* of the traversal.                                                       *)
(*                                                                         *)
(* In the examples, the notation `op(l, args) = <<l', result'>>` means     *)
(* that applying operation `op` to list `l` and arguments `args` yields    *)
(* list `l'` and result `result'`.  Lists are denoted according to their   *)
(* traversal order, ignoring the end node.  Values in the list are denoted *)
(* by unique letters `a`, `b`, `c`...  and the address of the node         *)
(* containing value `v` is denoted by `addr(v)`.  The lack of value is     *)
(* denoted by `none`.  For instance: `InsertAfter(<<a, b, c>>, addr(b), z) *)
(* = <<<<a, b, z, c>>, addr(z)>>` means that inserting `z` after the node  *)
(* containing `b` in list <<a, b, c>> yields list `<<a, b, z, c>>` and the *)
(* address of the node containing `z`.  The address of the end node (not   *)
(* represented here) is denoted by `end`.                                  *)
(*                                                                         *)
(* State and step invariants are formally proved with TLAPM in             *)
(* proofs.tla.                                                             *)
(***************************************************************************)

EXTENDS Integers, Sequences, FiniteSets

CONSTANT Value, Addr, NullAddr, None

ASSUME Axioms ==
  /\ NullAddr \in Addr
  /\ Value /= {}
  /\ None \notin Addr
  /\ None \notin Value

Node == [addr : Addr, val : Value]
List == UNION { [0..n-1 -> Node] : n \in Nat \ {0} }

VARIABLE l,     (* sequence of nodes *)
         result (* result of an operation *)

vars == <<l, result>>

-----------------------------------------------------------------------------
(* Helpers *)

(* Range of function `f`. *)
_Range(f) == {f[x] : x \in DOMAIN f}

(* Set of nodes of list `l_`. *)
_Nodes(l_) == _Range(l_)

(* Set of addresses of nodes of list `l_`. *)
_Addrs(l_) == {node.addr : node \in _Nodes(l_)}

(* Address not used by any node in list `l_`, and not null. *)
_NewAddr(l_) == CHOOSE x \in Addr : x \notin (_Addrs(l_) \union {NullAddr})

_NewAddrsSet(Addrs, n) == CHOOSE x \in [1..n -> Addr] :
  /\ (_Range(x) \intersect (Addrs \union {NullAddr})) = {}
  /\ \A i, j \in DOMAIN x : x[i] = x[j] => i = j

(* Sequence of `n` different addresses, not used by any node in
list `l_` and not null. *)
_NewAddrs(l_, n) ==
  _NewAddrsSet(_Addrs(l_), n)

(* Node that marks the end of any list. *)
_EndNode == [addr |-> NullAddr, val |-> (* arbitrary *) CHOOSE v \in Value : TRUE]

(* Length of list `l_`. The ending node is not counted. *)
_LenL(l_) == Cardinality(DOMAIN l_) - 1

(* Index of node at address `addr`, in the sequence of nodes of list `l_`.
Undefined if `addr` does not belong to any node in `l_`. *)
_IndexOf(l_, addr) == CHOOSE x \in 0.._LenL(l_) : l_[x].addr = addr

(* True iff the prefix of length `n` of lists `l1` and `l2` have the
same values. *)
_EqualUntil(n, l1, l2) ==
  \A i \in 0..n-1 :
    l1[i].val = l2[i].val

(* Minimum of integers `n` and `m`. *)
_Min(n, m) ==
  IF n < m THEN n ELSE m

(* Length of the longest common prefix (of values) of lists
`l1` and `l2`. *)
_LongestCommonPrefixSize(l1, l2) ==
  LET N == _Min(_LenL(l1), _LenL(l2)) IN
  CHOOSE n \in 0..N :
    /\ _EqualUntil(n, l1, l2)
    /\ \A m \in 0..N :
         _EqualUntil(m, l1, l2) => n >= m

(* Last element of a TLA+ sequence. Undefined if seq is empty. *)
_Last(seq) ==
  seq[Len(seq)]

WellFormed(l_) ==
   /\ l_[_LenL(l_)] = _EndNode
   /\ \A i \in 0.._LenL(l_)-1 : l_[i].addr /= NullAddr
   /\ \A i, j \in DOMAIN l_ : l_[i].addr = l_[j].addr => i = j

-----------------------------------------------------------------------------
(* List operations *)

(* Address of the beginning node. *)
Begin(l_) ==
  IF _LenL(l_) = 0 THEN NullAddr ELSE l_[0].addr

(* Address of the ending node (one after last). *)
End(l_) ==
  NullAddr

(* True iff the list is empty. *)
Empty(l_) ==
  _LenL(l_) = 0

(* New empty list. *)
Init ==
  /\ l = [i \in 0..0 |-> _EndNode]
  /\ result = None

(* Insert the value `v` at the head of the list, and return the
address of the new node.

Example: PushFront(<<a, b, c>>, z) = <<<<z, a, b, c>>, addr(z)>> 
Example: PushFront(<<>>, z) = <<<<z>>, addr(z)>>
*)
PushFront(v) ==
  /\ _Addrs(l) /= Addr
  /\ LET newNode == [addr |-> _NewAddr(l), val |-> v]
     IN /\ l' = [i \in 0.._LenL(l)+1 |-> IF i = 0 THEN newNode ELSE l[i - 1]]
        /\ result' = newNode.addr

(* Insert the value `v` after node at address `addr`, and return the
address of the new node.
Inserting after end is not authorized.

Example: InsertAfter(<<a, b, c>>, addr(a), z) = <<<<a, z, b, c>>, addr(z)>>
Example: InsertAfter(<<a, b, c>>, addr(c), z) = <<<<a, b, c, z>>, addr(z)>>
*)
InsertAfter(addr, v) ==
  /\ addr \in _Addrs(l)
  /\ addr /= End(l)
  /\ _Addrs(l) /= Addr
  /\ LET j == _IndexOf(l, addr)
         newNode == [addr |-> _NewAddr(l), val |-> v]
     IN /\ l' = [i \in 0.._LenL(l)+1 |->
             IF i <= j THEN l[i] ELSE
               IF i = j+1 THEN newNode ELSE l[i-1]]
        /\ result' = newNode.addr

(* Insert the sequence of values `seqVals` after node at address `addr`,
in the same order, and return the address of the last inserted node,
or `addr` if `seqVals` is empty.
`seqVals` is a TLA+ sequence, i.e. indexed from 1.
Inserting an empty sequence of values is valid and a no-op.
Inserting after end is not authorized.

Example: InsertRangeAfter(<<a, b, c>>, addr(a), <<y, z>>) = <<<<a, y, z, b, c>>, addr(z)>>
Example: InsertRangeAfter(<<a, b, c>>, addr(a), <<>>) = <<<<a, b, c>>, addr(a)>>
*)
InsertRangeAfter(addr, seqVals) ==
  /\ addr \in _Addrs(l)
  /\ addr /= End(l)
  /\ Cardinality(Addr) - Cardinality(_Addrs(l)) >= Len(seqVals)
  /\ LET j == _IndexOf(l, addr)
         newAddrs == _NewAddrs(l, Len(seqVals))
     IN /\ l' = [i \in 0.._LenL(l)+Len(seqVals) |->
             IF i <= j
             THEN l[i]
             ELSE IF i <= j+Len(seqVals)
                  THEN [addr |-> newAddrs[i-j], val |-> seqVals[i-j]]
                  ELSE l[i-Len(seqVals)]]
        /\ result' = IF newAddrs = <<>> THEN addr ELSE _Last(newAddrs)

(* Insert the sequence of values `seqVals` at the head of the list, in
the same order, and return the address of the last inserted node, or
that of the beginning node if `seqVals` is empty. 
`seqVals` is a TLA+ sequence, i.e. indexed from 1.
Pushing an empty sequence of values is valid and a no-op.

Example: PushRangeFront(<<a, b, c>>, <<y, z>>) = <<<<y, z, a, b, c>>, addr(z)>>
Example: PushRangeFront(<<a, b, c>>, <<>>) = <<<<a, b, c>>, addr(a)>>
Example: PushRangeFront(<<>>, <<>>) = <<<<>>, end>>
*)
PushRangeFront(seqVals) ==
  /\ Cardinality(Addr) - Cardinality(_Addrs(l)) >= Len(seqVals)
  /\ LET newAddrs == _NewAddrs(l, Len(seqVals))
     IN /\ l' = [i \in 0.._LenL(l)+Len(seqVals) |->
             IF i < Len(seqVals)
             THEN [addr |-> newAddrs[i+1], val |-> seqVals[i+1]]
             ELSE l[i - Len(seqVals)]]
        /\ result' = IF newAddrs = <<>> THEN Begin(l) ELSE _Last(newAddrs)

(* Erase the node after the node at address `addr`, and return the address
of the node after the erased one.
Erasing after the last element is valid and a no-op.
Erasing after end is not authorized.

Example: EraseAfter(<<a, b, c>>, addr(a)) = <<<<a, c>>, addr(c)>>
Example: EraseAfter(<<a, b>>, addr(a)) = <<<<a>>, end>> 
*)
EraseAfter(addr) ==
  /\ addr \in _Addrs(l)
  /\ addr /= End(l)
  /\ LET j == _IndexOf(l, addr)
     IN /\ l' = IF j = _LenL(l)-1
                THEN l (* erase after the last *)
                ELSE [i \in 0.._LenL(l)-1 |-> IF i <= j THEN l[i] ELSE l[i + 1]]
        /\ result' = l'[j+1].addr

(* Erase the range of nodes in (`begin`, `end`), where `begin` and `end` are
addresses, and return `end`.
Erasing an empty range (i.e. next(`begin`) = `end`) is valid and a no-op.
Erasing after end is not authorized.
`end` must be strictly after begin.

Example: EraseRangeAfter(<<a, b, c, d>>, addr(a), addr(d)) = <<<<a, d>>, addr(d)>>
Example: EraseRangeAfter(<<a, b, c, d>>, addr(b), end) = <<<<a, b>>, end>>
Example: EraseRangeAfter(<<a, b, c, d>>, addr(a), addr(b)) = <<<<a, b, c, d>>, addr(b)>>
Example: EraseRangeAfter(<<a, b, c, d>>, addr(d), end) = <<<<a, b, c, d>>, end>>
*)
EraseRangeAfter(begin, end) ==
  /\ {begin, end} \subseteq _Addrs(l)
  /\ _IndexOf(l, begin) < _IndexOf(l, end)
  /\ LET b == _IndexOf(l, begin)
         e == _IndexOf(l, end)
     IN /\ l' = [i \in 0.._LenL(l)-(e-b-1) |-> IF i <= b THEN l[i] ELSE l[i + (e-b-1)]]
        /\ result' = end

(* Remove the head node and return its value, if the list is not empty. Removing
the head of an empty list is valid and is a no-op (`none` is returned).

Example: PopFront(<<a, b, c>>) = <<<<b, c>>, a>>
Example: PopFront(<<>>) = <<<<>>, none>>
*)
PopFront ==
  /\ l' = IF Empty(l) THEN l ELSE [i \in 0.._LenL(l)-1 |-> l[i+1]]
  /\ result' = IF Empty(l) THEN None ELSE l[0].val

(* Reverse the list. The end node is not affected.

Example: Reverse(<<a, b, c, d>>) = <<<<d, c, b, a>>, none>>
Example: Reverse(<<>>) = <<<<>>, none>>
*)
Reverse ==
  /\ l' = [i \in 0.._LenL(l) |->
       IF i = _LenL(l) THEN l[i] (* end *) ELSE l[_LenL(l) - 1 - i]]
  /\ result' = None

(* Remove all nodes of the list.

Example: Clear(<<a, b, c>>) = <<<<>>, none>>
Example: Clear(<<>>) = <<<<>>, none>>
*)
Clear ==
  /\ l' = [i \in 0..0 |-> _EndNode]
  /\ result' = None

(* Get the `src` list's nodes without any change, i.e. no new node is allocated.
Typically, `src` would also be cleared, which is not described here.

Example: Steal(<<a, b, c>>, <<x, y>>) = <<<<x, y>>, none>>
*)
Steal(src) ==
  /\ src \in List
  /\ WellFormed(src)
  /\ _Addrs(src) \intersect _Addrs(l) = {NullAddr}
  /\ l' = src
  /\ result' = None

(* Copy `src` list's values, reusing existing nodes as much as possible.
If `src` is shorter than, or same size as `l`, no new node is allocated:
values are copied and `l` is truncated if necessary.
If `src` is longer (say, n2 elements) than `l` (say, n1 elements), the n1 existing
nodes of `l` are reused, only their values change, and n2-n1 new nodes are allocated,
with their values matching `src`.
*)
Assign(src) ==
  /\ src \in List
  /\ WellFormed(src)
  /\ LET L1 == _LenL(l)
         L2 == _LenL(src)
     IN /\ Cardinality(Addr) - Cardinality(_Addrs(l) \union _Addrs(src)) >= L2-L1
        /\ LET newAddrs == _NewAddrsSet(_Addrs(l) \union _Addrs(src), L2-L1)
           IN /\ l' = [i \in 0..L2 |-> [addr |-> IF i = L2
                                                 THEN src[i].addr
                                                 ELSE IF i < L1
                                                      THEN l[i].addr
                                                      ELSE newAddrs[i-L1+1],
                                      val |-> src[i].val]]
              /\ result' = None

SetValue(addr, v) ==
  /\ addr /= NullAddr
  /\ addr \in _Addrs(l)
  /\ l' = [l EXCEPT ![_IndexOf(l, addr)].val = v]
  /\ result' = None

(* Steal the nodes from the (`begin`, `end`) range of `src` (neither `begin` nor
`end` is included), and put them in `l` after `addr`. No new node is allocated.
Typically, the nodes would also be removed from `src`, which is not described here.
Splicing after end is not authorized.

Example: SpliceAfter(<<a, b, c, d>>, addr(c), <<x, y, z>>, addr(x), end) = <<<<a, b, c, y, z, d>>, none>>
*)
SpliceAfter(addr, src, begin, end) ==
  /\ addr \in _Addrs(l)
  /\ addr /= End(l)
  /\ src \in List
  /\ WellFormed(src)
  /\ _Addrs(src) \intersect _Addrs(l) = {NullAddr}
  /\ {begin, end} \subseteq _Addrs(src)
  /\ _IndexOf(src, begin) < _IndexOf(src, end)
  /\ LET b == _IndexOf(src, begin)
         e == _IndexOf(src, end)
         j == _IndexOf(l, addr)
         L1 == _LenL(l)
         L == e-b-1
     IN /\ l' = [i \in 0..L1+L |->
             IF i <= j
             THEN l[i]
             ELSE IF i <= j+L
                  THEN src[i-j+b]
                  ELSE l[i-L]]
        /\ result' = None

(* Three-way lexicographic comparison on lists, if `Cmp` is itself a three-way
comparison on values. Three-way comparisons respectively return -1/0/1 for
less/equal/greater. *)
CompareThreeWay(l1, l2, Cmp(_, _)) ==
  LET n == _LongestCommonPrefixSize(l1, l2) IN
  IF _LenL(l1) = n
  THEN IF _LenL(l2) = n THEN 0 ELSE -1
  ELSE IF _LenL(l2) = n THEN 1 ELSE Cmp(l1[n].val, l2[n].val)

Next ==
  \/ \E v \in Value : PushFront(v)
  \/ \E addr \in Addr, v \in Value : InsertAfter(addr, v)
  \/ \E addr \in Addr, seqVals \in Seq(Value) : InsertRangeAfter(addr, seqVals)
  \/ \E seqVals \in Seq(Value) : PushRangeFront(seqVals)
  \/ \E addr \in Addr : EraseAfter(addr)
  \/ \E begin, end \in Addr : EraseRangeAfter(begin, end)
  \/ PopFront
  \/ Reverse
  \/ Clear
  \/ \E src \in List : Steal(src)
  \/ \E src \in List : Assign(src)
  \/ \E addr \in Addr, val \in Value : SetValue(addr, val)
  \/ \E addr, begin, end \in Addr, src \in List : SpliceAfter(addr, src, begin, end)

Spec ==
  /\ Init
  /\ [][Next]_vars

-----------------------------------------------------------------------------
(* State invariants *)

TypeOK ==
  /\ l \in List
  /\ result \in Addr \union Value \union {None}

CorrectState ==
  /\ TypeOK
  /\ WellFormed(l)

EmptyBeginEnd ==
  Empty(l) <=> Begin(l) = End(l)

-----------------------------------------------------------------------------
(* Step invariants (temporal properties) *)

PushFrontNotEmptyStep ==
  \A v \in Value : PushFront(v) => ~ Empty(l')

PushFrontDefStep ==
  \A v \in Value : PushFront(v) =>
   LET L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = L1+1
      /\ l'[0].val = v
      /\ \A i \in 1..L2-1 : l'[i] = l[i-1]
      /\ result' = l'[0].addr

InsertAfterDefStep ==
  \A addr \in Addr, v \in Value : InsertAfter(addr, v) =>
   LET Idx == _IndexOf(l, addr)
       L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = L1+1
      /\ \A i \in 0..L2-1 :
           CASE i <= Idx  -> l'[i] = l[i]
             [] i = Idx+1 -> l'[i].val = v
             [] OTHER     -> l'[i] = l[i-1]
      /\ result' = l'[Idx+1].addr

InsertRangeAfterDefStep ==
  \A addr \in Addr, seqVals \in Seq(Value) : InsertRangeAfter(addr, seqVals) =>
   LET Idx == _IndexOf(l, addr)
       L1 == _LenL(l)
       L2 == _LenL(l')
       N  == Len(seqVals)
   IN /\ L2 = L1+N
      /\ \A i \in 0..L2-1 :
           CASE i <= Idx         -> l'[i] = l[i]
             [] i \in Idx+1..Idx+N -> l'[i].val = seqVals[i-Idx]
             [] OTHER            -> l'[i] = l[i-N]
      /\ result' = l'[Idx+N].addr

PushRangeFrontDefStep ==
  \A seqVals \in Seq(Value) : PushRangeFront(seqVals) =>
   LET L1 == _LenL(l)
       L2 == _LenL(l')
       N  == Len(seqVals)
   IN /\ L2 = L1+N
      /\ \A i \in 0..L2-1 :
           CASE i < N  -> l'[i].val = seqVals[i+1]
             [] OTHER  -> l'[i] = l[i-N]
      /\ result' = IF N = 0 THEN Begin(l) ELSE l'[N-1].addr

EraseAfterDefStep ==
  \A addr \in Addr : EraseAfter(addr) =>
   LET Idx == _IndexOf(l, addr)
       L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ IF Idx = _LenL(l)-1 (* last *)
         THEN UNCHANGED l
         ELSE /\ L2 = L1-1
              /\ \A i \in 0..L2-1 :
                   CASE i <= Idx -> l'[i] = l[i]
                     [] OTHER    -> l'[i] = l[i+1]
      /\ result' = l'[Idx+1].addr

EraseRangeAfterDefStep ==
  \A begin, end \in Addr : EraseRangeAfter(begin, end) =>
   LET B  == _IndexOf(l, begin)
       E  == _IndexOf(l, end)
       N  == E-B-1
       L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = L1 - N
      /\ \A i \in 0..L2-1 :
           CASE i <= B -> l'[i] = l[i]
             [] OTHER  -> l'[i] = l[i+N]
      /\ result' = end

PopFrontDefStep ==
  PopFront =>
   LET L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = IF L1 = 0 THEN L1 ELSE L1-1
      /\ IF L1 = 0
         THEN /\ l' = l
              /\ result' = None
         ELSE /\ \A i \in 0..L2-1 :
                   l'[i] = l[i+1]
              /\ result' = l[0].val

ReverseDefStep ==
  Reverse =>
   LET L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = L1
      /\ \A i \in 0..L2-1 :
           l'[i] = l[L2-i-1]
      /\ result' = None

ClearDefStep ==
  Clear =>
    /\ Empty(l')
    /\ result' = None

StealDefStep ==
  \A src \in List :
    Steal(src) =>
      /\ l' = src
      /\ result' = None

AssignDefStep ==
  \A src \in List :
    Assign(src) =>
      LET L1 == _LenL(l)
          L2 == _LenL(src)
      IN /\ _LenL(l') = L2
         /\ \A i \in 0..L2-1 :
              /\ IF i < L1 THEN l'[i].addr = l[i].addr ELSE l'[i].addr \notin (_Addrs(l) \union _Addrs(src))
              /\ l'[i].val = src[i].val
         /\ result' = None

SetValueDefStep ==
  \A addr \in Addr, v \in Value : SetValue(addr, v) =>
   LET Idx == _IndexOf(l, addr)
       L1 == _LenL(l)
       L2 == _LenL(l')
   IN /\ L2 = L1
      /\ \A i \in 0..L2 :
           CASE i = Idx -> /\ l'[i].addr = addr
                           /\ l'[i].val = v
             [] OTHER   -> l'[i] = l[i]
      /\ result' = None

SpliceAfterDefStep ==
  \A addr, begin, end \in Addr, src \in List : SpliceAfter(addr, src, begin, end) =>
   LET Idx == _IndexOf(l, addr)
       L1 == _LenL(l)
       L2 == _LenL(l')
       b == _IndexOf(src, begin)
       e == _IndexOf(src, end)
       L == e-b-1
   IN /\ L2 = L1+L
      /\ \A i \in 0..L2 :
           CASE i <= Idx             -> l'[i] = l[i]
             [] i \in Idx+1..Idx+L -> l'[i] = src[i-Idx+b]
             [] OTHER              -> l'[i] = l[i-L]
      /\ result' = None

NewNodesFreshStep ==
  (/\ ~ (\E src \in List : Assign(src))
   /\ ~ (\E addr \in Addr, v \in Value : SetValue(addr, v))) =>
    \A j \in DOMAIN l' :
      l'[j] \notin _Nodes(l) =>
        l'[j].addr \notin _Addrs(l)

InsertPushReverseDoNotLoseNodesStep ==
   (\/ \E addr \in Addr, v \in Value : InsertAfter(addr, v)
    \/ \E addr \in Addr, seqVals \in Seq(Value) : InsertRangeAfter(addr, seqVals)
    \/ \E v \in Value : PushFront(v)
    \/ \E seqVals \in Seq(Value) : PushRangeFront(seqVals)
    \/ Reverse) =>
         \A i \in DOMAIN l :
           \E j \in DOMAIN l' :
             l'[j] = l[i]

ErasePopReverseDoNotGainNodesStep ==
   (\/ \E addr \in Addr : EraseAfter(addr)
    \/ \E begin, end \in Addr : EraseRangeAfter(begin, end)
    \/ PopFront
    \/ Reverse) =>
         \A j \in DOMAIN l' :
           \E i \in DOMAIN l :
             l[i] = l'[j]

(* Conjunction of all step invariants: every step of the spec satisfies
CorrectStep or leaves `vars` unchanged. *)
CorrectStep ==
  /\ PushFrontNotEmptyStep
  /\ PushFrontDefStep
  /\ InsertAfterDefStep
  /\ InsertRangeAfterDefStep
  /\ PushRangeFrontDefStep
  /\ EraseAfterDefStep
  /\ EraseRangeAfterDefStep
  /\ PopFrontDefStep
  /\ ReverseDefStep
  /\ ClearDefStep
  /\ StealDefStep
  /\ AssignDefStep
  /\ SetValueDefStep
  /\ SpliceAfterDefStep
  /\ NewNodesFreshStep
  /\ InsertPushReverseDoNotLoseNodesStep
  /\ ErasePopReverseDoNotGainNodesStep

UnauthorizedOps ==
    /\ \A v \in Value : ~ ENABLED InsertAfter(End(l), v)
    /\ \A seqvals \in Seq(Value) : ~ ENABLED InsertRangeAfter(End(l), seqvals)
    /\ ~ ENABLED EraseAfter(End(l))
    /\ \A i, j \in 0.._LenL(l) :
         j <= i => ~ ENABLED EraseRangeAfter(l[i].addr, l[j].addr)

-----------------------------------------------------------------------------

CompareThreeWayReflexive(Cmp(_, _)) ==
  \A l1 \in List :
    CompareThreeWay(l1, l1, Cmp) = 0

CompareThreeWayAntisymmetric(Cmp(_, _)) ==
  (\A v1, v2 \in Value : Cmp(v1, v2) = -Cmp(v2, v1)) =>
    \A l1, l2 \in List :
      CompareThreeWay(l1, l2, Cmp) = -CompareThreeWay(l2, l1, Cmp)

CompareThreeWayEqual(Cmp(_, _)) ==
  (\A v1, v2 \in Value : Cmp(v1, v2) = 0 <=> v1 = v2) =>
    \A l1, l2 \in List :
      CompareThreeWay(l1, l2, Cmp) = 0 <=>
        ( /\ _LenL(l1) = _LenL(l2)
          /\ \A i \in 0.._LenL(l1)-1 : l1[i].val = l2[i].val )

=============================================================================
