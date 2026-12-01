From Stdlib Require Import Arith List.
Import ListNotations.
From Sorts Require Import Common Notations Shell TotalPreorderNat.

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
Example insert_before0 :         (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [9; 2; 7; 5; 3; 1] 0) 3 3 4 in
  seq2list a' 0 6 = [5; 2; 7; 9; 3; 1].
Proof. reflexivity. Qed.

Example insert_before1 :          (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [5; 2; 7; 9; 3; 1] 0) 4 3 5 in
  seq2list a' 0 6 = [5; 2; 7; 9; 3; 1].
Proof. reflexivity. Qed.

Example insert_before2 :          (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [5; 2; 7; 9; 3; 1] 0) 5 3 6 in
  seq2list a' 0 6 = [5; 2; 1; 9; 3; 7].
Proof. reflexivity. Qed.

Example insert_before3 :          (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [5; 2; 7; 9; 3; 1] 0) 5 2 6 in
  seq2list a' 0 6 = [5; 1; 7; 2; 3; 9].
Proof. reflexivity. Qed.

Example insert_before4 :          (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [5; 2; 7; 9; 3; 1] 0) 5 1 6 in
  seq2list a' 0 6 = [1; 5; 2; 7; 9; 3].
Proof. reflexivity. Qed.

Example insert_before5 :          (* 0  1  2  3  4  5 *)
  let a' := insert_before (list2seq [5; 2; 7; 9; 3; 1] 0) 5 0 6 in
  seq2list a' 0 6 = [5; 2; 7; 9; 3; 1].
Proof. reflexivity. Qed.

(*********************************************************************)
(* h_sort                                                            *)
(*********************************************************************)
Example h_sort0 : let a' := h_sort (list2seq [5; 2; 7; 9; 3; 1] 0) 3 3 3 in
  seq2list a' 0 6 = [5; 2; 1; 9; 3; 7].
Proof. reflexivity. Qed.

Example h_sort2 : let a' := h_sort (list2seq [5; 2; 7; 9; 3; 1] 0) 2 2 4 in
  seq2list a' 0 6 = [3; 1; 5; 2; 7; 9].
Proof. reflexivity. Qed.

Example h_sort3 : let a' := h_sort (list2seq [5; 2; 7; 9; 3; 1] 0) 4 1 2 in
  seq2list a' 0 6 = [1; 5; 2; 3; 7; 9].
Proof. reflexivity. Qed.

Example h_sort4 : let a' := h_sort (list2seq [5; 2; 7; 9; 3; 1] 0) 4 2 2 in
  seq2list a' 0 6 = [3; 1; 5; 2; 7; 9].
Proof. reflexivity. Qed.

Example h_sort5 : let a' := h_sort (list2seq [5; 2; 7; 9; 3; 1] 0) 2 4 0 in
  seq2list a' 0 6 = [5; 2; 7; 9; 3; 1].
Proof. reflexivity. Qed.

(* Compute let a' := h_sort (list2seq [7; 2; 5; 9] 0) 1 1 3 in
  seq2list a' 0 4. *)

Example h_sort6 : let a' := h_sort (list2seq [7; 2; 5; 9] 0) 1 1 3 in
  seq2list a' 0 4 = [2; 5; 7; 9].
Proof. reflexivity. Qed.

(*********************************************************************)
(* compute_h                                                         *)
(*********************************************************************)
Example compute_h0 : compute_h 1 0 0 = 1.
Proof. reflexivity. Qed.

Example compute_h1 : compute_h 1 4 4 = 1.
Proof. reflexivity. Qed.

Example compute_h2 : compute_h 1 5 5 = 1.
Proof. reflexivity. Qed.

Example compute_h3 : compute_h 1 10 10 = 4.
Proof. reflexivity. Qed.

Example compute_h4 : compute_h 1 20 20 = 13.
Proof. reflexivity. Qed.

Example compute_h5 : compute_h 1 39 39 = 13.
Proof. reflexivity. Qed.

Example compute_h6 : compute_h 1 52 52 = 40.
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

Example sort2 : let a' := sort (list2seq [7; 2; 5; 9] 0) 4 in
  seq2list a' 0 4 = [2; 5; 7; 9].
Proof. reflexivity. Qed.

Example sort3 : let a' := sort (list2seq [1; 7; 2; 5; 9; 2; 4] 0) 7 in
  seq2list a' 0 7 = [1; 2; 2; 4; 5; 7; 9].
Proof. reflexivity. Qed.
