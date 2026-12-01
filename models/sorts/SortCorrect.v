
From Sorts Require Import Notations Seq TotalPreorder.

Section Spec.

Generalizable Variables A.
Context {A : Type} `{TotalPreorder A}.

Definition sorted_until (len : ℕ) (a : ℕ → A) : Prop :=
  ∀ i j (H1 : i < len) (H2 : j < len) (H3 : i ≤ j),
    a i ≼ a j.

Definition has_range_below (len : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i (H1 : i < len),
    a i < len.

Definition injective_until {A : Type} (len : ℕ) (a : ℕ → A) : Prop :=
  ∀ i j (H1 : i < len) (H2 : j < len) (H3 : a i = a j),
    i = j.

Definition permutation_until (len : ℕ) (p : ℕ → ℕ) (a1 a2 : ℕ → A) : Prop :=
    has_range_below len p
  ∧ injective_until len p
  ∧ ∀ i, i < len → a1 i = a2 (p i).

Definition equal_after (len : ℕ) (a1 a2 : ℕ → A) : Prop :=
  ∀ i (H1 : i ≥ len),
    a1 i = a2 i.

Definition sort_correct (f : (ℕ → A) → ℕ → (ℕ → A)) : Prop :=
  ∀ (a : ℕ → A) (len : ℕ),
    sorted_until len (f a len)
  ∧ (∃ p : ℕ → ℕ, permutation_until len p a (f a len))
  ∧ equal_after len a (f a len).

(**************)

Definition sorted (a : seq A) : Prop :=
  ∀ i j, i < len a → j < len a → i ≤ j →
    v a i ≼ v a j.

Definition has_range_below_seq (a : seq ℕ) : Prop :=
  ∀ i, i < len a → v a i < len a.

Definition injective_seq {A : Type} (a : seq A) : Prop :=
  ∀ i j, i < len a → j < len a → v a i = v a j →
    i = j.

Definition permutation (p : seq ℕ) (a1 a2 : seq A) : Prop :=
    has_range_below_seq p
  ∧ injective_seq p
  ∧ ∀ i, i < len a1 → v a1 i = v a2 (v p i).

Definition equal_after_seq (a1 a2 : seq A) : Prop :=
  ∀ i, i ≥ len a1 →
    v a1 i = v a2 i.

Definition sort_correct_seq (f : seq A → seq A) : Prop :=
  ∀ a : seq A,
     sorted (f a)
  ∧ (∃ p : seq ℕ, len p = len a ∧ permutation p a (f a))
  ∧ equal_after_seq a (f a).

End Spec.