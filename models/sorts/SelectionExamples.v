From Stdlib Require Import Arith List.
Import ListNotations.
From Sorts Require Import Notations Selection TotalPreorder TotalPreorderNat.

Definition a : ℕ → ℕ := λ i, if i =? 0 then 7 else
                             if i =? 1 then 2 else
                             if i =? 2 then 5 else
                             if i =? 3 then 9 else
                             0.

Example ex1 : (let a' := sort a 4 in
  [a' 0; a' 1; a' 2; a' 3]) = [2; 5; 7; 9].
Proof. reflexivity. Qed.

Example ex2 : find_min_index a 0 1 3 = 1.
Proof. reflexivity. Qed.
