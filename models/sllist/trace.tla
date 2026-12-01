-------------------------------- MODULE trace --------------------------------
(***************************************************************************)
(* Trace generation for conformance testing of the C++ implementation      *)
(* (tests/test_sllist_tlc_traces.cpp).                                     *)
(*                                                                         *)
(* Same behaviors as `Spec` in main.tla (with the bounds of mc.tla),       *)
(* except that `SpliceAfter` is not generated, plus                        *)
(* a variable `op` recording which action produced each step and with      *)
(* which arguments, so that the C++ replay does not have to guess it.      *)
(***************************************************************************)
EXTENDS mc

VARIABLE op

tvars == <<l, result, op>>

(* `S`, as a state-level expression. TLC's simulator splits an action
\E x \in S : A(x) with a constant S into one sub-action per x, and picks
sub-actions uniformly: Steal and Assign (one sub-action per list of ListMC)
would then make up most of the steps. Quantifying over StateLevel(S) keeps one
sub-action per action of main.tla, so that actions are evenly represented. *)
StateLevel(S) == IF l = l THEN S ELSE {}

TInit ==
  /\ Init
  /\ op = <<"Init">>

TNext ==
  \/ \E v \in StateLevel(Value) : PushFront(v) /\ op' = <<"PushFront", v>>
  \/ \E addr \in StateLevel(Addr), v \in StateLevel(Value) :
       InsertAfter(addr, v) /\ op' = <<"InsertAfter", addr, v>>
  \/ \E addr \in StateLevel(Addr), seqVals \in StateLevel(Seq(Value)) :
       InsertRangeAfter(addr, seqVals) /\ op' = <<"InsertRangeAfter", addr, seqVals>>
  \/ \E seqVals \in StateLevel(Seq(Value)) :
       PushRangeFront(seqVals) /\ op' = <<"PushRangeFront", seqVals>>
  \/ \E addr \in StateLevel(Addr) : EraseAfter(addr) /\ op' = <<"EraseAfter", addr>>
  \/ \E begin, end \in StateLevel(Addr) :
       EraseRangeAfter(begin, end) /\ op' = <<"EraseRangeAfter", begin, end>>
  \/ PopFront /\ op' = <<"PopFront">>
  \/ Reverse /\ op' = <<"Reverse">>
  \/ Clear /\ op' = <<"Clear">>
  \/ \E src \in StateLevel(List) : Steal(src) /\ op' = <<"Steal", src>>
  \/ \E src \in StateLevel(List) : Assign(src) /\ op' = <<"Assign", src>>
  \/ \E addr \in StateLevel(Addr), val \in StateLevel(Value) :
       SetValue(addr, val) /\ op' = <<"SetValue", addr, val>>

TSpec == TInit /\ [][TNext]_tvars

=============================================================================
