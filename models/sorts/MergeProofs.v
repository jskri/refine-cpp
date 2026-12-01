(**********************************************************************)
(* Correctness of the merge sort in Merge.v (LLM-generated file)      *)
(**********************************************************************)
(* Informal argument. We write [x ≼ y] for [leb x y = true], and
   [x ⋠ y] for [leb x y = false].

   [merge a1 a2] runs [merge_impl] with [len a1 + len a2] steps; each
   step writes position [i = i1 + i2] with [v a1 i1] or [v a2 i2] and
   advances that cursor. Let [cat a1 a2] be the concatenation of the
   inputs (index [j < len a1] for [a1], [len a1 + j] for [a2]).

   - Frame: writes only happen below [len a1 + len a2], and the
     initial result is [v a1].
   - Sortedness: the prefix [0, i) is sorted, and every element of it
     is [≼] the next candidates [v a1 i1] and [v a2 i2]. The element
     written next is the smaller candidate, so both facts are kept
     (using that [a1] and [a2] are sorted, and [x ⋠ y → y ≼ x]).
   - Permutation: a map [p] from consumed input indices to output
     positions, injective and below [i]. Consuming an input sends it
     to [i], which is above every earlier image.

   [sort_impl] splits at [mid = len a / 2], sorts both halves, and
   merges. Its permutation sends [i < mid] to [p1 i] and [i >= mid]
   to [mid + p2 (i - mid)] (an injection into [cat]), followed by the
   merge permutation. Indices [>= len a] are untouched by the merge
   (it keeps [v s1]), and by the left recursive call. The fuel
   [len a] is enough since each half is shorter than [a]. *)

From Stdlib Require Import Arith Bool Lia.
From Sorts Require Import Common Merge Notations Proofs Seq SortCorrect TotalPreorder.

Section Proofs.
Context {A : Type} `{TotalPreorder A}.

(*********************************************************************)
(* merge                                                             *)
(*********************************************************************)
(* The two inputs of a merge, one after the other. *)
Definition cat (a1 a2 : seq A) (j : ℕ) : A :=
  if j <? len a1 then v a1 j else v a2 (j - len a1).

Definition merge_post (a1 a2 : seq A) (r : ℕ → A) : Prop :=
    (∀ k, len a1 + len a2 ≤ k → r k = v a1 k)
  ∧ (∀ x y, x ≤ y → y < len a1 + len a2 → r x ≼ r y)
  ∧ ∃ q, (∀ j, j < len a1 + len a2 → q j < len a1 + len a2)
       ∧ (∀ x y, x < len a1 + len a2 → y < len a1 + len a2 → q x = q y → x = y)
       ∧ (∀ j, j < len a1 + len a2 → cat a1 a2 j = r (q j)).

Lemma merge_impl_inv : ∀ (a1 a2 : seq A), sorted a1 → sorted a2 →
  ∀ fuel res i1 i2 (p : ℕ → ℕ),
  i1 ≤ len a1 → i2 ≤ len a2 → i1 + i2 + fuel = len a1 + len a2 →
  (∀ k, len a1 + len a2 ≤ k → res k = v a1 k) →
  (∀ x y, x ≤ y → y < i1 + i2 → res x ≼ res y) →
  (∀ k, k < i1 + i2 →
     (i1 < len a1 → res k ≼ v a1 i1) ∧ (i2 < len a2 → res k ≼ v a2 i2)) →
  (∀ j, j < i1 ∨ (len a1 ≤ j ∧ j < len a1 + i2) →
     p j < i1 + i2 ∧ res (p j) = cat a1 a2 j) →
  (∀ x y, x < i1 ∨ (len a1 ≤ x ∧ x < len a1 + i2) →
          y < i1 ∨ (len a1 ≤ y ∧ y < len a1 + i2) → p x = p y → x = y) →
  merge_post a1 a2 (merge_impl a1 a2 res i1 i2 (i1 + i2) fuel).
Proof.
  intros a1 a2 Hs1 Hs2. unfold sorted in Hs1, Hs2.
  induction fuel as [|fuel IH];
    intros res i1 i2 p Hi1 Hi2 Hf Hfr Hso Hbd Hp Hinj; cbn [merge_impl].
  - (* All inputs consumed: [i1 = len a1] and [i2 = len a2]. *)
    unfold merge_post. split; [exact Hfr|split].
    + intros x y Hxy Hy. apply Hso; lia.
    + exists p. split; [|split].
      * intros j Hj. pose proof (proj1 (Hp j ltac:(lia))). lia.
      * intros x y Hx Hy. apply Hinj; lia.
      * intros j Hj. symmetry. exact (proj2 (Hp j ltac:(lia))).
  - match goal with |- context [if ?b then _ else _] => destruct b eqn:B end.
    + (* Take [v a1 i1]. *)
      apply andb_true_iff in B as [L1 B]. apply Nat.ltb_lt in L1.
      assert (Hkey : i2 < len a2 → v a1 i1 ≼ v a2 i2).
      { intros L2. apply orb_true_iff in B as [B|B]; [|exact B].
        apply negb_true_iff, Nat.ltb_ge in B. lia. }
      replace (i1 + i2 + 1) with (i1 + 1 + i2) by lia.
      apply (IH _ (i1 + 1) i2 (λ j, if j =? i1 then i1 + i2 else p j)).
      * lia.
      * lia.
      * lia.
      * intros k Hk. cbv beta. eqb_cases; [lia | apply Hfr, Hk].
      * intros x y Hxy Hy. cbv beta. eqb_cases;
          first [ apply leb_refl | lia
                | exact (proj1 (Hbd x ltac:(lia)) L1) | apply Hso; lia ].
      * intros k Hk. cbv beta. split; intros Lk; eqb_cases.
        -- apply Hs1; lia.
        -- apply leb_trans with (v a1 i1);
             [exact (proj1 (Hbd k ltac:(lia)) L1) | apply Hs1; lia].
        -- exact (Hkey Lk).
        -- exact (proj2 (Hbd k ltac:(lia)) Lk).
      * intros j Hj. cbv beta. destruct (Nat.eqb_spec j i1) as [->|Hne].
        -- rewrite !Nat.eqb_refl. split; [lia|].
           unfold cat. destruct (Nat.ltb_spec i1 (len a1)); [reflexivity | lia].
        -- destruct (Hp j ltac:(lia)) as [Hpj Hrj]. split; [lia|].
           destruct (Nat.eqb_spec (p j) (i1 + i2)); [lia | exact Hrj].
      * intros x y Hx Hy. cbv beta.
        destruct (Nat.eqb_spec x i1), (Nat.eqb_spec y i1); intros Hxy.
        -- lia.
        -- pose proof (proj1 (Hp y ltac:(lia))). lia.
        -- pose proof (proj1 (Hp x ltac:(lia))). lia.
        -- apply Hinj; [lia | lia | exact Hxy].
    + (* Take [v a2 i2]. *)
      apply andb_false_iff in B.
      assert (L2 : i2 < len a2).
      { destruct B as [B|B].
        - apply Nat.ltb_ge in B. lia.
        - apply orb_false_iff in B as [B _].
          apply negb_false_iff, Nat.ltb_lt in B. exact B. }
      assert (Hkey : i1 < len a1 → v a2 i2 ≼ v a1 i1).
      { intros L1. destruct B as [B|B].
        - apply Nat.ltb_ge in B. lia.
        - apply orb_false_iff in B as [_ B]. apply leb_false, B. }
      replace (i1 + i2 + 1) with (i1 + (i2 + 1)) by lia.
      apply (IH _ i1 (i2 + 1) (λ j, if j =? len a1 + i2 then i1 + i2 else p j)).
      * lia.
      * lia.
      * lia.
      * intros k Hk. cbv beta. eqb_cases; [lia | apply Hfr, Hk].
      * intros x y Hxy Hy. cbv beta. eqb_cases;
          first [ apply leb_refl | lia
                | exact (proj2 (Hbd x ltac:(lia)) L2) | apply Hso; lia ].
      * intros k Hk. cbv beta. split; intros Lk; eqb_cases.
        -- exact (Hkey Lk).
        -- exact (proj1 (Hbd k ltac:(lia)) Lk).
        -- apply Hs2; lia.
        -- apply leb_trans with (v a2 i2);
             [exact (proj2 (Hbd k ltac:(lia)) L2) | apply Hs2; lia].
      * intros j Hj. cbv beta. destruct (Nat.eqb_spec j (len a1 + i2)) as [->|Hne].
        -- rewrite !Nat.eqb_refl. split; [lia|].
           unfold cat. destruct (Nat.ltb_spec (len a1 + i2) (len a1)); [lia|].
           f_equal. lia.
        -- destruct (Hp j ltac:(lia)) as [Hpj Hrj]. split; [lia|].
           destruct (Nat.eqb_spec (p j) (i1 + i2)); [lia | exact Hrj].
      * intros x y Hx Hy. cbv beta.
        destruct (Nat.eqb_spec x (len a1 + i2)), (Nat.eqb_spec y (len a1 + i2));
          intros Hxy.
        -- lia.
        -- pose proof (proj1 (Hp y ltac:(lia))). lia.
        -- pose proof (proj1 (Hp x ltac:(lia))). lia.
        -- apply Hinj; [lia | lia | exact Hxy].
Qed.

Lemma merge_correct : ∀ a1 a2, sorted a1 → sorted a2 →
  merge_post a1 a2 (merge_impl a1 a2 (v a1) 0 0 0 (len a1 + len a2)).
Proof.
  intros a1 a2 Hs1 Hs2.
  apply (merge_impl_inv a1 a2 Hs1 Hs2 _ (v a1) 0 0 (λ j, j));
    intros; first [reflexivity | lia | exfalso; lia].
Qed.

(*********************************************************************)
(* sort_impl                                                         *)
(*********************************************************************)
Definition sort_post (a s : seq A) : Prop :=
    len s = len a
  ∧ sorted s
  ∧ (∃ p, (∀ i, i < len a → p i < len a)
        ∧ (∀ x y, x < len a → y < len a → p x = p y → x = y)
        ∧ (∀ i, i < len a → v a i = v s (p i)))
  ∧ (∀ k, len a ≤ k → v s k = v a k).

Lemma sort_post_refl : ∀ a, len a < 2 → sort_post a a.
Proof.
  intros a Ha. unfold sort_post, sorted. split; [reflexivity|split; [|split]].
  - intros i j Hi Hj Hij. replace i with 0 by lia. replace j with 0 by lia.
    apply leb_refl.
  - exists (λ i, i). split; [|split]; intros; auto.
  - intros. reflexivity.
Qed.

Lemma sort_impl_correct : ∀ fuel a, len a ≤ fuel → sort_post a (sort_impl a fuel).
Proof.
  induction fuel as [|fuel IH]; intros a Ha; cbn [sort_impl].
  - apply sort_post_refl. lia.
  - destruct (Nat.ltb_spec (len a) 2) as [L|L]; [apply sort_post_refl, L|].
    cbv zeta.
    remember (len a / 2) as mid eqn:Emid.
    assert (Hmid : 1 ≤ mid ∧ mid < len a).
    { pose proof (Nat.div_mod_eq (len a) 2).
      pose proof (Nat.mod_upper_bound (len a) 2). lia. }
    pose proof (IH {| v := v a; len := mid |}) as IHl.
    pose proof (IH {| v := λ k, v a (k + mid); len := len a - mid |}) as IHr.
    remember (sort_impl {| v := v a; len := mid |} fuel) as s1.
    remember (sort_impl {| v := λ k, v a (k + mid); len := len a - mid |} fuel) as s2.
    destruct IHl as (Hl1 & Hls & (p1 & Hp1r & Hp1i & Hp1) & Hlf); [cbn; lia|].
    destruct IHr as (Hr1 & Hrs & (p2 & Hp2r & Hp2i & Hp2) & _); [cbn; lia|].
    cbn [v len] in Hl1, Hp1r, Hp1i, Hp1, Hlf, Hr1, Hp2r, Hp2i, Hp2.
    destruct (merge_correct s1 s2 Hls Hrs) as (Hmf & Hms & (q & Hqr & Hqi & Hq)).
    (* Send the input into [cat s1 s2]. *)
    pose (f := λ i, if i <? mid then p1 i else mid + p2 (i - mid)).
    assert (Hfr : ∀ i, i < len a → f i < len a).
    { intros i Hi. unfold f. destruct (Nat.ltb_spec i mid); cbv iota.
      - pose proof (Hp1r i ltac:(lia)). lia.
      - pose proof (Hp2r (i - mid) ltac:(lia)). lia. }
    assert (Hfi : ∀ x y, x < len a → y < len a → f x = f y → x = y).
    { intros x y Hx Hy. unfold f.
      destruct (Nat.ltb_spec x mid), (Nat.ltb_spec y mid); cbv iota; intros E.
      - apply Hp1i; [lia | lia | exact E].
      - pose proof (Hp1r x ltac:(lia)). lia.
      - pose proof (Hp1r y ltac:(lia)). lia.
      - assert (x - mid = y - mid) by (apply Hp2i; lia). lia. }
    assert (Hfa : ∀ i, i < len a → v a i = cat s1 s2 (f i)).
    { intros i Hi. unfold f, cat. rewrite Hl1.
      destruct (Nat.ltb_spec i mid); cbv iota.
      - pose proof (Hp1r i ltac:(lia)).
        destruct (Nat.ltb_spec (p1 i) mid); [apply Hp1; lia | lia].
      - destruct (Nat.ltb_spec (mid + p2 (i - mid)) mid); [lia|].
        replace (mid + p2 (i - mid) - mid) with (p2 (i - mid)) by lia.
        rewrite <- Hp2 by lia. f_equal. lia. }
    unfold sort_post, merge. cbn [v len]. split; [lia|split; [|split]].
    + unfold sorted. cbn [v len]. intros i j Hi Hj Hij. apply Hms; lia.
    + exists (λ i, q (f i)). cbv beta. split; [|split].
      * intros i Hi. pose proof (Hfr i Hi).
        pose proof (Hqr (f i) ltac:(lia)). lia.
      * intros x y Hx Hy Hxy. apply Hfi; [lia | lia |].
        pose proof (Hfr x Hx). pose proof (Hfr y Hy).
        apply Hqi; [lia | lia | exact Hxy].
      * intros i Hi. rewrite (Hfa i Hi). apply Hq.
        pose proof (Hfr i Hi). lia.
    + intros k Hk. rewrite Hmf by lia. apply Hlf. lia.
Qed.

(*********************************************************************)
(* Main theorem                                                      *)
(*********************************************************************)
Theorem sort_is_correct : sort_correct_seq (A:=A) sort.
Proof.
  intros a. unfold sort.
  destruct (sort_impl_correct (len a) a (le_n _))
    as (Hl & Hs & (p & Hpr & Hpi & Hp) & Hf).
  split; [exact Hs|split].
  - exists {| v := p; len := len a |}. split; [reflexivity|].
    unfold permutation, has_range_below_seq, injective_seq. cbn [v len].
    split; [exact Hpr | split; [exact Hpi | exact Hp]].
  - unfold equal_after_seq. intros i Hi. symmetry. apply Hf, Hi.
Qed.

End Proofs.
