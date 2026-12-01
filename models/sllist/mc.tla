--------------------------------- MODULE mc ---------------------------------
EXTENDS main, TLC

(* Constants *)
AddrMC     == 0..4
NullAddrMC == 0
ValueMC    == {5, 6}
NoneMC     == -1

(* Definition overrides *)
NatMC    == 0..6
IntMC    == -1..6
SeqMC(S) ==
  IF S = Value
  THEN {
    <<>>,
    <<5>>, <<6>>,
    <<5, 5>>, <<5, 6>>, <<6, 5>>, <<6, 6>>,
    <<5, 5, 5>>, <<5, 6, 5>>, <<6, 6, 5>>
    }
  ELSE {<<>>}

List0 == {[i \in 0..0 |-> _EndNode]}

List1 == {[i \in 0..1 |-> CASE i = 0 -> [addr |-> a, val |-> v]
                            [] OTHER -> _EndNode] : <<a, v>> \in Addr \X Value}

List2 == {[i \in 0..2 |-> CASE i = 0 -> [addr |-> a1, val |-> v1]
                            [] i = 1 -> [addr |-> a2, val |-> v2]
                            [] OTHER -> _EndNode] : <<a1, a2, v1, v2>> \in Addr \X Addr \X Value \X Value}

List3 == {[i \in 0..3 |-> CASE i = 0 -> [addr |-> a1, val |-> v1]
                            [] i = 1 -> [addr |-> a2, val |-> v2]
                            [] i = 2 -> [addr |-> a3, val |-> v3]
                            [] OTHER -> _EndNode] : <<a1, a2, a3, v1, v2, v3>> \in Addr \X Addr \X Addr \X Value \X Value \X Value}

ListMC == List0 \union List1 \union List2 \union List3

(* Action constraints *)
ActionConstraintMC == _LenL(l') <= 3

(* Invariants *)
CorrectStateMC == _LenL(l) <= 3 => CorrectState

(* Properties *)
PushFrontNotEmptyStepMC               == [][PushFrontNotEmptyStep]_vars
PushFrontDefStepMC                    == [][PushFrontDefStep]_vars
InsertAfterDefStepMC                  == [][InsertAfterDefStep]_vars
InsertRangeAfterDefStepMC             == [][InsertRangeAfterDefStep]_vars
PushRangeFrontDefStepMC               == [][PushRangeFrontDefStep]_vars
EraseAfterDefStepMC                   == [][EraseAfterDefStep]_vars
EraseRangeAfterDefStepMC              == [][EraseRangeAfterDefStep]_vars
PopFrontDefStepMC                     == [][PopFrontDefStep]_vars
ReverseDefStepMC                      == [][ReverseDefStep]_vars
ClearDefStepMC                        == [][ClearDefStep]_vars
StealDefStepMC                        == [][StealDefStep]_vars
AssignDefStepMC                       == [][AssignDefStep]_vars
SetValueDefStepMC                     == [][SetValueDefStep]_vars
SpliceAfterDefStepMC                  == [][SpliceAfterDefStep]_vars
NewNodesFreshStepMC                   == [][NewNodesFreshStep]_vars
InsertPushReverseDoNotLoseNodesStepMC == [][InsertPushReverseDoNotLoseNodesStep]_vars
ErasePopReverseDoNotGainNodesStepMC   == [][ErasePopReverseDoNotGainNodesStep]_vars
UnauthorizedOpsMC                     == [][UnauthorizedOps]_vars

=============================================================================
