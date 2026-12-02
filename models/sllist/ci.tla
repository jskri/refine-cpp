--------------------------------- MODULE ci ---------------------------------
(***************************************************************************)
(* Smaller bounds than mc.tla, for CI (ci/check.sh tlc): ci.cfg checks the *)
(* same invariant and properties as mc.cfg, with 3 addresses (besides      *)
(* NullAddr), lists of at most 2 nodes and sequences of at most 2 values.  *)
(* mc.cfg remains the full model check (hours). ci.cfg: about a minute.    *)
(***************************************************************************)
EXTENDS mc

AddrCI == 0..3

SeqCI(S) ==
  IF S = Value
  THEN {<<>>, <<5>>, <<6>>, <<5, 5>>, <<5, 6>>, <<6, 5>>, <<6, 6>>}
  ELSE {<<>>}

(* List1 and List2 of mc.tla, over Addr (= AddrCI). *)
ListCI == List0 \union List1 \union List2

ActionConstraintCI == _LenL(l') <= 2

CorrectStateCI == _LenL(l) <= 2 => CorrectState

=============================================================================
