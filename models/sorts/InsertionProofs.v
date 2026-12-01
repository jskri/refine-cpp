(*************************************************************************)
(* Correctness of the insertion sort in Insertion.v (LLM-generated file) *)
(*************************************************************************)
(* Informal argument. We write [x ≼ y] for [leb x y = true], and
   [x ⋠ y] for [leb x y = false].

   [sort a len = sort_impl a 1 (len-1)], and [sort_impl a i len] calls
   [insert_before] at i, i+1, ..., i+len-1. [insert_before a i] moves
   the element at [i] down by swapping it with its left neighbour while
   that neighbour is strictly greater.

   - Frame: [insert_before a i] only touches indices [<= i], so
     [sort_impl a i len] leaves indices [>= i+len] unchanged.
   - Sortedness: [insert_before] keeps the invariant "[a x ≼ a y] for
     all [x <= y < m] with [y ≠ i]", i.e. [0, m) is sorted except for
     pairs ending at the hole [i]. When there is no swap, [a (i-1) ≼ a i]
     fills in the missing pairs by transitivity. When there is a swap,
     the hole moves to [i-1]. At [i = 0] the only missing pair is (0,0).
     Starting from [sorted_until i a] with [m = i+1], this shows that
     [insert_before a i] is [sorted_until (i+1)].
   - Permutation: each swap is a permutation on [0, n) for any [n]
     above both indices, and permutations compose, so both
     [insert_before] and [sort_impl] give a permutation.
   - At top level, [1 + (len-1) = len] when [len > 0], and the case
     [len = 0] is trivial. *)

From Stdlib Require Import Arith Lia.
From Sorts Require Import Common Insertion Notations Proofs SortCorrect TotalPreorder.

Section Proofs.
Context {A : Type} `{TotalPreorder A}.

(*********************************************************************)
(* insert_before                                                     *)
(*********************************************************************)
Lemma insert_before_frame : ∀ i (a : ℕ → A) k,
  i < k → insert_before a i k = a k.
Proof.
  induction i as [|i IH]; intros a k Hk; cbn [insert_before]; [reflexivity|].
  destruct (negb (leb (a i) (a (S i)))); [|reflexivity].
  rewrite IH by lia. unfold swap. eqb_cases; reflexivity || lia.
Qed.

Lemma insert_before_perm : ∀ i (a : ℕ → A) n,
  i < n → ∃ p, permutation_until n p a (insert_before a i).
Proof.
  induction i as [|i IH]; intros a n Hn; cbn [insert_before].
  - exists (λ k, k). apply perm_id.
  - destruct (negb (leb (a i) (a (S i)))).
    + destruct (IH (swap a (S i) i) n) as (q & Hq); [lia|].
      exists (λ k, q (swap_idx (S i) i k)).
      apply (perm_comp n (swap_idx (S i) i) q a (swap a (S i) i));
        [apply perm_swap; lia | exact Hq].
    + exists (λ k, k). apply perm_id.
Qed.

(* [0, m) is sorted except for pairs ending at the hole [i]; inserting
   at [i] closes the hole. *)
Lemma insert_before_sorted : ∀ i (a : ℕ → A) m,
  i < m →
  (∀ x y, x ≤ y → y < m → y ≠ i → a x ≼ a y) →
  ∀ x y, x ≤ y → y < m → insert_before a i x ≼ insert_before a i y.
Proof.
  induction i as [|i IH]; intros a m Hm Ha x y Hxy Hy; cbn [insert_before].
  - destruct (Nat.eq_dec y 0) as [->|]; [|apply Ha; lia].
    replace x with 0 by lia. apply leb_refl.
  - destruct (leb (a i) (a (S i))) eqn:E; cbn [negb].
    + (* No swap: [a i ≼ a (S i)] fills in the pairs ending at [S i]. *)
      destruct (Nat.eq_dec y (S i)) as [->|]; [|apply Ha; lia].
      destruct (Nat.eq_dec x (S i)) as [->|]; [apply leb_refl|].
      apply leb_trans with (a i); [apply Ha; lia | exact E].
    + (* Swap: the hole moves from [S i] to [i]. *)
      apply (IH _ m); [lia | | lia | lia].
      intros x' y' Hxy' Hy' Hyi'. unfold swap.
      eqb_cases;
        first [ apply leb_refl | now apply leb_false | apply Ha; lia | lia ].
Qed.

Lemma insert_before_extends : ∀ i (a : ℕ → A),
  sorted_until i a → sorted_until (S i) (insert_before a i).
Proof.
  unfold sorted_until. intros i a Ha x y Hx Hy Hxy.
  apply (insert_before_sorted i a (S i)); [lia | | lia | lia].
  intros x' y' ? ? ?. apply Ha; lia.
Qed.

(*********************************************************************)
(* sort_impl                                                         *)
(*********************************************************************)
Lemma sort_impl_frame : ∀ len (a : ℕ → A) i k,
  i + len ≤ k → sort_impl a i len k = a k.
Proof.
  induction len as [|len IH]; intros a i k Hk; cbn [sort_impl]; [reflexivity|].
  rewrite IH by lia. apply insert_before_frame. lia.
Qed.

Lemma sort_impl_perm : ∀ len (a : ℕ → A) i n,
  i + len ≤ n → ∃ p, permutation_until n p a (sort_impl a i len).
Proof.
  induction len as [|len IH]; intros a i n Hn; cbn [sort_impl].
  - exists (λ k, k). apply perm_id.
  - destruct (insert_before_perm i a n) as (p & Hp); [lia|].
    destruct (IH (insert_before a i) (i+1) n) as (q & Hq); [lia|].
    exists (λ k, q (p k)). exact (perm_comp n p q a _ _ Hp Hq).
Qed.

Lemma sort_impl_sorted : ∀ len (a : ℕ → A) i,
  sorted_until i a → sorted_until (i + len) (sort_impl a i len).
Proof.
  induction len as [|len IH]; intros a i Ha; cbn [sort_impl].
  - now rewrite Nat.add_0_r.
  - replace (i + S len) with (i + 1 + len) by lia.
    apply IH. replace (i + 1) with (S i) by lia.
    apply insert_before_extends, Ha.
Qed.

(*********************************************************************)
(* Main theorem                                                      *)
(*********************************************************************)
Theorem sort_is_correct : sort_correct (A:=A) sort.
Proof.
  intros a len. unfold sort. destruct len as [|len].
  - cbn [Nat.sub sort_impl]. split; [|split].
    + intros x y Hx. lia.
    + exists (λ k, k). apply perm_id.
    + intros k _. reflexivity.
  - replace (S len - 1) with len by lia. split; [|split].
    + assert (Hs : sorted_until (1 + len) (sort_impl a 1 len)).
      { apply sort_impl_sorted. intros x y Hx Hy _.
        replace x with 0 by lia. replace y with 0 by lia. apply leb_refl. }
      intros x y Hx Hy Hxy. apply Hs; lia.
    + apply sort_impl_perm. lia.
    + intros k Hk. symmetry. apply sort_impl_frame. lia.
Qed.

End Proofs.
