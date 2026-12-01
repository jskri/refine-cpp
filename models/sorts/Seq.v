From Sorts Require Import Notations.

Record seq (A : Type) := {
  v : ℕ → A;
  len : ℕ
}.

Arguments v {_}.
Arguments len {_}.
