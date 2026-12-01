(*********************************************************************)
(* Lemmas shared by the *Proofs.v files (LLM-generated file)         *)
(*********************************************************************)
(* We write [x ≼ y] for [leb x y = true], and [x ⋠ y] for
   [leb x y = false].

   - Preorder: [≼] is total and transitive, and totality gives
     reflexivity ([x ≼ x]) and [x ⋠ y → y ≼ x].
   - Permutations: the identity is a permutation, swapping two indices
     below [n] is a permutation on [0, n), and permutations compose.

   The swap of two positions of a sequence is written here as the
   λ-term [λ k, if k =? i then a j else if k =? j then a i else a k],
   which [Common.swap] unfolds to. *)

From Stdlib Require Import Arith Lia.
From Sorts Require Import Notations SortCorrect TotalPreorder.

(* Case-split every [x =? y] in the goal. *)
Ltac eqb_cases :=
  repeat match goal with
  | |- context [?x =? ?y] => destruct (Nat.eqb_spec x y); subst
  end.

(*********************************************************************)
(* swap                                                              *)
(*********************************************************************)
(* [swap] on indices, as opposed to [swap] on sequences. *)
Definition swap_idx (i j k : ℕ) : ℕ :=
  if k =? i then j else if k =? j then i else k.

Lemma swap_idx_range : ∀ i j k n, i < n → j < n → k < n → swap_idx i j k < n.
Proof. intros. unfold swap_idx. eqb_cases; lia. Qed.

Lemma swap_idx_inj : ∀ i j x y, swap_idx i j x = swap_idx i j y → x = y.
Proof. intros i j x y. unfold swap_idx. eqb_cases; lia. Qed.

Lemma swap_apply : ∀ {A} (a : ℕ → A) i j k,
  (λ k, if k =? i then a j else if k =? j then a i else a k) (swap_idx i j k) = a k.
Proof.
  intros. unfold swap_idx.
  destruct (Nat.eqb_spec k i) as [->|]; [|destruct (Nat.eqb_spec k j) as [->|]];
    cbv beta; eqb_cases; reflexivity || lia.
Qed.

Section Proofs.
Context {A : Type} `{TotalPreorder A}.

(*********************************************************************)
(* Total preorder facts                                              *)
(*********************************************************************)
Lemma leb_refl : ∀ x, x ≼ x.
Proof. intros x. now destruct (leb_total x x). Qed.

Lemma leb_false : ∀ x y, x ⋠ y → y ≼ x.
Proof.
  intros x y Hxy. destruct (leb_total x y) as [Hyx|Hyx]; [|exact Hyx].
  congruence.
Qed.

(*********************************************************************)
(* Permutations                                                      *)
(*********************************************************************)
Lemma perm_id : ∀ n (a : ℕ → A), permutation_until n (λ k, k) a a.
Proof.
  unfold permutation_until, has_range_below, injective_until.
  intros. split; [|split]; cbv beta; auto.
Qed.

Lemma perm_swap : ∀ n (a : ℕ → A) i j,
  i < n → j < n →
  permutation_until n (swap_idx i j) a
    (λ k, if k =? i then a j else if k =? j then a i else a k).
Proof.
  unfold permutation_until, has_range_below, injective_until.
  intros n a i j Hi Hj. split; [|split].
  - intros k Hk. now apply swap_idx_range.
  - intros x y _ _. apply swap_idx_inj.
  - intros k _. symmetry. apply swap_apply.
Qed.

Lemma perm_comp : ∀ n p q (a b c : ℕ → A),
  permutation_until n p a b → permutation_until n q b c →
  permutation_until n (λ k, q (p k)) a c.
Proof.
  unfold permutation_until, has_range_below, injective_until.
  intros n p q a b c (Hpr & Hpi & Hp) (Hqr & Hqi & Hq). cbv beta.
  split; [|split].
  - intros k Hk. apply Hqr, Hpr, Hk.
  - intros x y Hx Hy Hxy. apply Hpi; [exact Hx | exact Hy |].
    apply Hqi; [apply Hpr, Hx | apply Hpr, Hy | exact Hxy].
  - intros k Hk. rewrite Hp by exact Hk. apply Hq, Hpr, Hk.
Qed.

End Proofs.
