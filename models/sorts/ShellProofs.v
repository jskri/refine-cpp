(**********************************************************************)
(* Correctness of the Shell sort in Shell.v (LLM-generated file)      *)
(**********************************************************************)
(* Informal argument. We write [x ≼ y] for [leb x y = true], and
   [x ⋠ y] for [leb x y = false].

   [sort a len] computes a Knuth gap [h] (1, 4, 13, 40, ...) with
   [compute_h], then [sort_impl] runs one [h_sort] pass per gap
   h, h/3, h/9, ..., stopping when the gap reaches 0. [h_sort a h h n]
   calls [insert_before] at h, h+1, ..., h+n-1, and
   [insert_before a i h] moves the element at [i] down by steps of [h]
   while the element [h] positions to its left is strictly greater.

   - Frame: [insert_before a i h] only touches indices [<= i], so a
     pass [h_sort a h h (len-h)] leaves indices [>= len] unchanged.
   - Permutation: each swap is a permutation on [0, n) for any [n]
     above both indices, and permutations compose.
   - Sortedness: we do not need the classical fact that h-sorting
     preserves k-sortedness. Knuth gaps satisfy [(3h+1)/3 = h], so the
     sequence of gaps always ends with a pass at gap 1, and the fuel
     [h] is enough to reach it. A pass at gap 1 is an insertion sort,
     which sorts any input; the earlier passes only affect speed. The
     gap-1 proof is the one of InsertionProofs.v, with fuel. *)

From Stdlib Require Import Arith Lia.
From Sorts Require Import Common Notations Proofs Shell SortCorrect TotalPreorder.

(*********************************************************************)
(* Knuth gaps                                                        *)
(*********************************************************************)
Inductive knuth : ℕ → Prop :=
| knuth_1 : knuth 1
| knuth_S : ∀ h, knuth h → knuth (3*h + 1).

Lemma knuth_pos : ∀ h, knuth h → 0 < h.
Proof. intros h Hh. destruct Hh; lia. Qed.

Lemma knuth_div3 : ∀ h, (3*h + 1) / 3 = h.
Proof. intros h. symmetry. apply Nat.div_unique with 1; lia. Qed.

Lemma compute_h_knuth : ∀ fuel h len, knuth h → knuth (compute_h h len fuel).
Proof.
  induction fuel as [|fuel IH]; intros h len Hh; cbn [compute_h]; [exact Hh|].
  destruct (h <? len/3); [apply IH, knuth_S, Hh | exact Hh].
Qed.

Section Proofs.
Context {A : Type} `{TotalPreorder A}.

(*********************************************************************)
(* insert_before                                                     *)
(*********************************************************************)
Lemma insert_before_frame : ∀ fuel i h (a : ℕ → A) k,
  i < k → insert_before a i h fuel k = a k.
Proof.
  induction fuel as [|fuel IH]; intros i h a k Hk; cbn [insert_before];
    [reflexivity|].
  destruct (i <? h); [reflexivity|].
  destruct (negb (leb (a (i-h)) (a i))); [|reflexivity].
  rewrite IH by lia. unfold swap. eqb_cases; reflexivity || lia.
Qed.

Lemma insert_before_perm : ∀ fuel i h (a : ℕ → A) n,
  i < n → ∃ p, permutation_until n p a (insert_before a i h fuel).
Proof.
  induction fuel as [|fuel IH]; intros i h a n Hn; cbn [insert_before].
  - exists (λ k, k). apply perm_id.
  - destruct (i <? h); [exists (λ k, k); apply perm_id|].
    destruct (negb (leb (a (i-h)) (a i))).
    + destruct (IH (i-h) h (swap a i (i-h)) n) as (q & Hq); [lia|].
      exists (λ k, q (swap_idx i (i-h) k)).
      apply (perm_comp n (swap_idx i (i-h)) q a (swap a i (i-h)));
        [apply perm_swap; lia | exact Hq].
    + exists (λ k, k). apply perm_id.
Qed.

(* Gap 1. [0, m) is sorted except for pairs ending at the hole [i];
   inserting at [i] closes the hole, given enough fuel. *)
Lemma insert_before_sorted : ∀ fuel i (a : ℕ → A) m,
  i < fuel → i < m →
  (∀ x y, x ≤ y → y < m → y ≠ i → a x ≼ a y) →
  ∀ x y, x ≤ y → y < m → insert_before a i 1 fuel x ≼ insert_before a i 1 fuel y.
Proof.
  induction fuel as [|fuel IH]; intros i a m Hf Hm Ha x y Hxy Hy; [lia|].
  cbn [insert_before]. destruct (Nat.ltb_spec i 1) as [Hi|Hi].
  - assert (i = 0) by lia. subst i.
    destruct (Nat.eq_dec y 0) as [->|]; [|apply Ha; lia].
    replace x with 0 by lia. apply leb_refl.
  - destruct i as [|i]; [lia|]. replace (S i - 1) with i by lia.
    destruct (leb (a i) (a (S i))) eqn:E; cbn [negb].
    + (* No swap: [a i ≼ a (S i)] fills in the pairs ending at [S i]. *)
      destruct (Nat.eq_dec y (S i)) as [->|]; [|apply Ha; lia].
      destruct (Nat.eq_dec x (S i)) as [->|]; [apply leb_refl|].
      apply leb_trans with (a i); [apply Ha; lia | exact E].
    + (* Swap: the hole moves from [S i] to [i]. *)
      apply (IH i _ m); try lia.
      intros x' y' Hxy' Hy' Hyi'. unfold swap.
      eqb_cases;
        first [ apply leb_refl | now apply leb_false | apply Ha; lia | lia ].
Qed.

Lemma insert_before_extends : ∀ i (a : ℕ → A),
  sorted_until i a → sorted_until (S i) (insert_before a i 1 (i+1)).
Proof.
  unfold sorted_until. intros i a Ha x y Hx Hy Hxy.
  apply (insert_before_sorted (i+1) i a (S i)); [lia | lia | | lia | lia].
  intros x' y' ? ? ?. apply Ha; lia.
Qed.

(*********************************************************************)
(* h_sort                                                            *)
(*********************************************************************)
Lemma h_sort_frame : ∀ len (a : ℕ → A) i h k,
  i + len ≤ k → h_sort a i h len k = a k.
Proof.
  induction len as [|len IH]; intros a i h k Hk; cbn [h_sort]; [reflexivity|].
  rewrite IH by lia. apply insert_before_frame. lia.
Qed.

Lemma h_sort_perm : ∀ len (a : ℕ → A) i h n,
  i + len ≤ n → ∃ p, permutation_until n p a (h_sort a i h len).
Proof.
  induction len as [|len IH]; intros a i h n Hn; cbn [h_sort].
  - exists (λ k, k). apply perm_id.
  - destruct (insert_before_perm (i+1) i h a n) as (p & Hp); [lia|].
    destruct (IH (insert_before a i h (i+1)) (i+1) h n) as (q & Hq); [lia|].
    exists (λ k, q (p k)). exact (perm_comp n p q a _ _ Hp Hq).
Qed.

Lemma h_sort_sorted : ∀ len (a : ℕ → A) i,
  sorted_until i a → sorted_until (i + len) (h_sort a i 1 len).
Proof.
  induction len as [|len IH]; intros a i Ha; cbn [h_sort].
  - now rewrite Nat.add_0_r.
  - replace (i + S len) with (i + 1 + len) by lia.
    apply IH. pose proof (insert_before_extends i a Ha) as Hs.
    now rewrite Nat.add_1_r in Hs |- *.
Qed.

(* One pass of [sort_impl], as a frame and a permutation on [0, len).
   When [h > len] the pass is empty since [len - h = 0]. *)
Lemma h_pass_frame : ∀ (a : ℕ → A) h len k,
  len ≤ k → h_sort a h h (len-h) k = a k.
Proof.
  intros a h len k Hk. destruct (Nat.le_gt_cases h len).
  - apply h_sort_frame. lia.
  - replace (len - h) with 0 by lia. reflexivity.
Qed.

Lemma h_pass_perm : ∀ (a : ℕ → A) h len,
  ∃ p, permutation_until len p a (h_sort a h h (len-h)).
Proof.
  intros a h len. destruct (Nat.le_gt_cases h len).
  - apply h_sort_perm. lia.
  - replace (len - h) with 0 by lia. exists (λ k, k). apply perm_id.
Qed.

(*********************************************************************)
(* sort_impl                                                         *)
(*********************************************************************)
Lemma sort_impl_0 : ∀ fuel (a : ℕ → A) len, sort_impl a 0 len fuel = a.
Proof. intros [|fuel] a len; reflexivity. Qed.

Lemma sort_impl_frame : ∀ fuel (a : ℕ → A) h len k,
  len ≤ k → sort_impl a h len fuel k = a k.
Proof.
  induction fuel as [|fuel IH]; intros a h len k Hk; cbn [sort_impl];
    [reflexivity|].
  destruct (0 <? h); [|reflexivity].
  rewrite IH by exact Hk. now apply h_pass_frame.
Qed.

Lemma sort_impl_perm : ∀ fuel (a : ℕ → A) h len,
  ∃ p, permutation_until len p a (sort_impl a h len fuel).
Proof.
  induction fuel as [|fuel IH]; intros a h len; cbn [sort_impl].
  - exists (λ k, k). apply perm_id.
  - destruct (0 <? h); [|exists (λ k, k); apply perm_id].
    destruct (h_pass_perm a h len) as (p & Hp).
    destruct (IH (h_sort a h h (len-h)) (h/3) len) as (q & Hq).
    exists (λ k, q (p k)). exact (perm_comp len p q a _ _ Hp Hq).
Qed.

(* The gaps of a Knuth [h] end with 1, reached within [h] passes, and
   the pass at gap 1 sorts. *)
Lemma sort_impl_sorted : ∀ fuel (a : ℕ → A) h len,
  knuth h → h ≤ fuel → sorted_until len (sort_impl a h len fuel).
Proof.
  induction fuel as [|fuel IH]; intros a h len Hh Hf.
  - apply knuth_pos in Hh. lia.
  - cbn [sort_impl]. destruct (Nat.ltb_spec 0 h) as [_|Hh0];
      [|apply knuth_pos in Hh; lia].
    destruct Hh as [|h' Hh'].
    + replace (1/3) with 0 by reflexivity. rewrite sort_impl_0.
      assert (Hs : sorted_until (1 + (len-1)) (h_sort a 1 1 (len-1))).
      { apply h_sort_sorted. intros x y Hx Hy _.
        replace x with 0 by lia. replace y with 0 by lia. apply leb_refl. }
      intros x y Hx Hy Hxy. apply Hs; lia.
    + rewrite knuth_div3. apply IH; [exact Hh' | lia].
Qed.

(*********************************************************************)
(* Main theorem                                                      *)
(*********************************************************************)
Theorem sort_is_correct : sort_correct (A:=A) sort.
Proof.
  intros a len. unfold sort.
  pose proof (compute_h_knuth (len/3) 1 len knuth_1) as Hk.
  split; [|split].
  - apply sort_impl_sorted; [exact Hk | lia].
  - apply sort_impl_perm.
  - intros k Hk'. symmetry. apply sort_impl_frame. exact Hk'.
Qed.

End Proofs.
