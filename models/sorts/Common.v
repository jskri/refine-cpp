From Stdlib Require Import Arith.
From Sorts Require Import Notations.

Definition swap {A : Type} (a : ℕ → A) (i i' : ℕ) : ℕ → A :=
  λ k, if k =? i  then a i' else
       if k =? i' then a i  else
       a k.
