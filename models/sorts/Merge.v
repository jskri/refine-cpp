From Stdlib Require Import Arith Bool.
From Sorts Require Import Common Notations Seq SortCorrect TotalPreorder.

Section Spec.

Generalizable Variables A.
Context {A : Type} `{TotalPreorder A}.

Fixpoint merge_impl (a1 a2 : seq A) (res : ℕ → A) (i1 i2 i fuel : ℕ) : ℕ → A :=
  match fuel with
  | O => res
  | S fuel' =>
    if (i1 <? len a1) && (!(i2 <? len a2) || (v a1 i1 ≼? v a2 i2)) then
      merge_impl a1 a2 (λ k, if k =? i then v a1 i1 else res k) (i1+1) i2 (i+1) fuel'
    else
      merge_impl a1 a2 (λ k, if k =? i then v a2 i2 else res k) i1 (i2+1) (i+1) fuel'
  end.

Definition merge (a1 a2 : seq A) : seq A :=
  {|v := merge_impl a1 a2 (v a1) 0 0 0 (len a1 + len a2); len := len a1 + len a2|}.

Fixpoint sort_impl (a : seq A) (fuel : ℕ) : seq A :=
  match fuel with
  | O => a
  | S fuel' =>
    if len a <? 2 then
      a
    else
      let mid := (len a)/2 in
      let a1 := sort_impl {|v := v a; len := mid|} fuel' in
      let a2 := sort_impl {|v := λ k, v a (k+mid); len := len a - mid|} fuel' in
      merge a1 a2
  end.

Definition sort (a : seq A) : seq A :=
  sort_impl a (len a).

End Spec.
