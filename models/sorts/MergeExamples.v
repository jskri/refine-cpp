From Stdlib Require Import Arith List.
Import ListNotations.
From Sorts Require Import Common Notations Merge Seq TotalPreorderNat.

Definition to_seq (l : list ℕ) : seq ℕ :=
  {|v := λ k : ℕ, if k <? length l then nth k l 0 else 0; len := length l|}.

Fixpoint to_list_impl (a : ℕ → ℕ) (len i : ℕ) : list ℕ :=
  match len with
  | O => []
  | S len' => (a i) :: to_list_impl a len' (i+1)
  end.

Definition to_list (a : seq ℕ) : list ℕ :=
  to_list_impl (v a) (len a) 0.

(*********************************************************************)
(* merge                                                             *)
(*********************************************************************)
Example merge0 : let a' := merge (to_seq []) (to_seq []) in
        to_list a' = [].
Proof. reflexivity. Qed.

Example merge1 : let a' := merge (to_seq []) (to_seq [7]) in
        to_list a' = [7].
Proof. reflexivity. Qed.

Example merge2 : let a' := merge (to_seq [1]) (to_seq []) in
        to_list a' = [1].
Proof. reflexivity. Qed.

Example merge3 : let a' := merge (to_seq [1]) (to_seq [7]) in
        to_list a' = [1; 7].
Proof. reflexivity. Qed.

Example merge4 : let a' := merge (to_seq [7]) (to_seq [1]) in
        to_list a' = [1; 7].
Proof. reflexivity. Qed.

Example merge5 : let a' := merge (to_seq [1; 3]) (to_seq [2]) in
        to_list a' = [1; 2; 3].
Proof. reflexivity. Qed.

Example merge6 : let a' := merge (to_seq [2]) (to_seq [1; 3]) in
        to_list a' = [1; 2; 3].
Proof. reflexivity. Qed.

Example merge7 : let a' := merge (to_seq [1; 3]) (to_seq [2; 4]) in
        to_list a' = [1; 2; 3; 4].
Proof. reflexivity. Qed.

Example merge8 : let a' := merge (to_seq [1; 3; 5]) (to_seq [2; 4]) in
        to_list a' = [1; 2; 3; 4; 5].
Proof. reflexivity. Qed.

Example merge9 : let a' := merge (to_seq [1; 3]) (to_seq [2; 4; 5]) in
        to_list a' = [1; 2; 3; 4; 5].
Proof. reflexivity. Qed.

Example merge10 : let a' := merge (to_seq [1; 3; 3]) (to_seq [2; 4; 5]) in
        to_list a' = [1; 2; 3; 3; 4; 5].
Proof. reflexivity. Qed.

Example merge11 : let a' := merge (to_seq [1; 3; 3; 6]) (to_seq [2; 4; 5]) in
        to_list a' = [1; 2; 3; 3; 4; 5; 6].
Proof. reflexivity. Qed.

(*********************************************************************)
(* sort                                                              *)
(*********************************************************************)
Example sort0 : let a' := sort (to_seq []) in
  to_list a' = [].
Proof. reflexivity. Qed.

Example sort1 : let a' := sort (to_seq [7]) in
  to_list a' = [7].
Proof. reflexivity. Qed.

Example sort2 : let a' := sort (to_seq [7; 2; 5; 9]) in
  to_list a' = [2; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort3 : let a' := sort (to_seq [1; 7; 2; 5; 9; 2; 4]) in
  to_list a' = [1; 2; 2; 4; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort4 : let a' := sort (to_seq [1; 7; 2; 5; 9; 5; 2; 4]) in
  to_list a' = [1; 2; 2; 4; 5; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort5 : let a' := sort (to_seq [7; 2; 5; 9; 3; 5; 2; 4; 1]) in
  to_list a' = [1; 2; 2; 3; 4; 5; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort6 : let a' := sort (to_seq [7; 2; 0; 5; 9; 3; 8; 5; 2; 4; 1]) in
  to_list a' = [0; 1; 2; 2; 3; 4; 5; 5; 7; 8; 9].
Proof. reflexivity. Qed.

Example sort7 : let a' := sort (to_seq [7; 4; 2; 0; 5; 9; 3; 8; 5; 7; 2; 4; 1]) in
  to_list a' = [0; 1; 2; 2; 3; 4; 4; 5; 5; 7; 7; 8; 9].
Proof. reflexivity. Qed.

Example sort8 : let a' := sort (to_seq [7; 4; 2; 0; 5; 9; 3; 8; 5; 7; 2; 4; 1; 2; 2; 2; 2; 2]) in
  to_list a' = [0; 1; 2; 2; 2; 2; 2; 2; 2; 3; 4; 4; 5; 5; 7; 7; 8; 9].
Proof. reflexivity. Qed.

Example sort9 : let a' := sort (to_seq [7; 9; 8; 7; 6; 5; 4; 3; 2; 1; 0; 4; 2; 0; 5; 9; 3; 8; 5; 7; 2; 4; 1; 2; 2; 2; 2; 2]) in
  to_list a' = [0; 0; 1; 1; 2; 2; 2; 2; 2; 2; 2; 2; 3; 3; 4; 4; 4; 5; 5; 5; 6; 7; 7; 7; 8; 8; 9; 9].
Proof. reflexivity. Qed.
