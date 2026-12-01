From Stdlib Require Import Arith.
From Sorts Require Import Common Notations SortCorrect TotalPreorder.

Section Spec.

Generalizable Variables A.
Context {A : Type} `{TotalPreorder A}.

Fixpoint insert_before (a : ℕ → A) (i : ℕ) : ℕ → A :=
  match i with
  | O => a
  | S i' =>
    if ! (a i' ≼? a i) then
      insert_before (swap a i i') i'
    else
      a
  end.

Fixpoint sort_impl (a : ℕ → A) (i len : ℕ) : ℕ → A :=
  match len with
  | O => a
  | S len' =>
    let a' := insert_before a i in
    sort_impl a' (i+1) len'
  end.

Definition sort (a : ℕ → A) (len : ℕ) : ℕ → A :=
  sort_impl a 1 (len-1). (* len-1=0 when len=0 by def of - on nats *)

End Spec.
