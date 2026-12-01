From Stdlib Require Import Arith.
From Sorts Require Import Common Notations SortCorrect TotalPreorder.

Section Spec.

Generalizable Variables A.
Context {A : Type} `{TotalPreorder A}.

Fixpoint insert_before (a : ℕ → A) (i h fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => a
  | S fuel' =>
    if i <? h then
      a
    else
      (if ! (a (i-h) ≼? a i) then
        insert_before (swap a i (i-h)) (i-h) h fuel'
      else
        a)
  end.

Fixpoint h_sort (a : ℕ → A) (i h len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
      let a' := insert_before a i h (i+1) in
      h_sort a' (i+1) h len'
  end.

Fixpoint sort_impl (a : ℕ → A) (h len fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => a
  | S fuel' =>
    if 0 <? h then
      let a' := h_sort a h h (len-h) in
      sort_impl a' (h/3) len fuel'
    else
      a
  end.

Fixpoint compute_h (h len fuel : ℕ) : ℕ :=
  match fuel with
  | O => h
  | S fuel' =>
    if h <? len/3 then
      compute_h (3*h + 1) len fuel'
    else
      h
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  let h := compute_h 1 len (len/3) in
  sort_impl a h len h.

End Spec.
