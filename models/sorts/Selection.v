From Stdlib Require Import Arith List.
From Sorts Require Import Common Notations SortCorrect TotalPreorder.

Section Spec.

Generalizable Variables A.
Context {A : Type} `{TotalPreorder A}.

Fixpoint find_min_index (a : ℕ → A) (min i len : ℕ) : ℕ :=
  match len with
  | O => min
  | S len' =>
    let min' := if a min ≼? a i then min else i in
    find_min_index a min' (i+1) len'
  end.

Fixpoint sort_impl (a : ℕ → A) (i len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
    let j := find_min_index a i (i+1) len' in
    let a' := swap a i j in
    sort_impl a' (i+1) len'
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  sort_impl a 0 len.

End Spec.
