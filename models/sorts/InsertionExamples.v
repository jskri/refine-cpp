From Stdlib Require Import Arith List.
Import ListNotations.
From Sorts Require Import Common Insertion Notations TotalPreorderNat.

Definition list2seq {A : Type} (l : list A) (default : A) : ℕ → A :=
  λ k : ℕ, if k <? length l then nth k l default else default.

Fixpoint seq2list {A : Type} (a : ℕ → A) (i len : ℕ): list A :=
  match len with
  | O => []
  | S len' => (a i) :: seq2list a (i+1) len'
  end.

(*********************************************************************)
(* swap                                                              *)
(*********************************************************************)
Example swap1 : let a' := swap (list2seq [7; 2; 5; 9] 0) 0 1 in
  seq2list a' 0 4 = [2; 7; 5; 9].
Proof. reflexivity. Qed.

Example swap_self : let a' := swap (list2seq [7; 2; 5; 9] 0) 1 1 in
  seq2list a' 0 4 = [7; 2; 5; 9].
Proof. reflexivity. Qed.

Example swap_limit : let a' := swap (list2seq [7; 2; 5; 9] 0) 0 3 in
  seq2list a' 0 4 = [9; 2; 5; 7].
Proof. reflexivity. Qed.

(*********************************************************************)
(* insert_before                                                     *)
(*********************************************************************)
Example insert_before0 :
  let a' := insert_before (list2seq [9; 2; 7; 5] 0) 0 in
  seq2list a' 0 4 = [9; 2; 7; 5].
Proof. reflexivity. Qed.

Example insert_before1 :
  let a' := insert_before (list2seq [9; 2; 7; 5] 0) 1 in
  seq2list a' 0 4 = [2; 9; 7; 5].
Proof. reflexivity. Qed.

Example insert_before2 :
  let a' := insert_before (list2seq [2; 9; 7; 5] 0) 2 in
  seq2list a' 0 4 = [2; 7; 9; 5].
Proof. reflexivity. Qed.

Example insert_before3 :
  let a' := insert_before (list2seq [2; 7; 9; 5] 0) 3 in
  seq2list a' 0 4 = [2; 5; 7; 9].
Proof. reflexivity. Qed.

(*********************************************************************)
(* sort                                                              *)
(*********************************************************************)
Example sort0 : let a' := sort (list2seq [] 0) 0 in
  seq2list a' 0 0 = [].
Proof. reflexivity. Qed.

Example sort1 : let a' := sort (list2seq [7] 0) 1 in
  seq2list a' 0 1 = [7].
Proof. reflexivity. Qed.

Example sort4 : let a' := sort (list2seq [7; 2; 5; 9] 0) 4 in
  seq2list a' 0 4 = [2; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort7 : let a' := sort (list2seq [1; 7; 2; 5; 9; 2; 4] 0) 7 in
  seq2list a' 0 7 = [1; 2; 2; 4; 5; 7; 9].
Proof. reflexivity. Qed.
