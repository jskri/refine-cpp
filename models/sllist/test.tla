------------------------------ MODULE test ------------------------------
EXTENDS TLAPS

THEOREM \A A, B : A \union B = B \union A
BY Zenon

THEOREM \A A, B, C : ((A => B) /\ (B => C)) => (A => C)
BY Zenon

=============================================================================
