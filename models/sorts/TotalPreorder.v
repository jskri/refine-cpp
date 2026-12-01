From Sorts Require Import Notations.

Class TotalPreorder (A : Type) := {
  leb : A → A → bool;
  leb_total : ∀ x y, leb x y = true ∨ leb y x = true;
  leb_trans : ∀ x y z, leb x y = true → leb y z = true → leb x z = true
}.

Notation "x ≼ y" := (leb x y = true) (at level 70). (* ≼ is \preccurlyeq in LaTeX *)
Notation "x ⋠ y" := (leb x y = false) (at level 70). (* ⋠ is \npreccurlyeq in LaTeX *)
Notation "x ≼? y" := (leb x y) (at level 70).
Notation "x ⋠? y" := (negb (leb x y)) (at level 70).
