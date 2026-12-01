From Stdlib Require Import Arith.
From Sorts Require Import Notations TotalPreorder.

Lemma nat_leb_total : ∀ (x y : ℕ),
  Nat.leb x y = true ∨ Nat.leb y x = true.
Proof.
  intros.
  enough (x ≤ y ∨ y ≤ x) by now repeat rewrite Nat.leb_le.
  apply Nat.le_ge_cases.
Qed.

Lemma nat_leb_trans : ∀ (x y z : ℕ),
  Nat.leb x y = true → Nat.leb y z = true → Nat.leb x z = true.
Proof.
  intros x y z.
  enough (x ≤ y → y ≤ z → x ≤ z) by now repeat rewrite Nat.leb_le.
  apply Nat.le_trans.
Qed.

Instance total_preorder_nat : TotalPreorder ℕ := {
  leb := Nat.leb;
  leb_total := nat_leb_total;
  leb_trans := nat_leb_trans
}.
