(*************************************************************************)
(* Correctness of the selection sort in Selection.v (LLM-generated file) *)
(*************************************************************************)
(* Informal argument. We write [x ≼ y] for [leb x y = true], and
   [x ⋠ y] for [leb x y = false].

   [sort_impl a i len] works on the window W = [i, i+len). In one step,
   [j := find_min_index a i (i+1) (len-1)] is the index of a minimum of
   [a] on W. Then [a' := swap a i j] exchanges positions [i] and [j], and the recursion
   continues on [i+1, i+len).

   - Min: [find_min_index a m s n] returns [r] with [r = m] or
     [s <= r < s+n], [a r ≼ a m], and [a r ≼ a k] for every [k] in
     [s, s+n). When m = i and s = i+1, this gives [j] in W and
     [a j ≼ a k] for every [k] in W.
   - Frame: the swap only changes [i] and [j], which are both in W, and
     the recursion leaves indices [< i+1] unchanged. So the result agrees
     with [a] outside W, and the result at [i] is [a' i = a j].
   - Sortedness: when x > i, the induction hypothesis covers it. When
     x = i, we need [a j ≼ b y], where [b] is the result. The window values of [a'] are all
     [≽ a j], and the recursive call only rearranges window values, so
     they stay [≽ a j]. This is the separate "lower bound preserved"
     lemma, which avoids needing surjectivity of the permutation (a
     pigeonhole argument).
   - Permutation: [a k = a' (swap_idx i j k)] ([perm_swap]). The
     induction hypothesis gives [q] with [a' k = b (q k)], so take
     [p := q ∘ swap_idx i j] ([perm_comp]). Base case: [p := id]
     ([perm_id]).
   - At top level i = 0, so [0, i+len) = [0, len), which is exactly what
     [sort_correct] asks for. *)

From Stdlib Require Import Arith Lia.
From Sorts Require Import Common Notations Proofs Selection SortCorrect TotalPreorder.

Section Proofs.
Context {A : Type} `{TotalPreorder A}.

(*********************************************************************)
(* find_min_index                                                    *)
(*********************************************************************)
(* One step of [find_min_index]: keep [m] or switch to [s]. *)
Lemma find_min_step : ∀ (a : ℕ → A) m s,
  let m' := if leb (a m) (a s) then m else s in
  (m' = m ∨ m' = s) ∧ a m' ≼ a m ∧ a m' ≼ a s.
Proof.
  intros a m s m'. unfold m'.
  destruct (leb (a m) (a s)) eqn:E.
  - split; [now left|]. split; [apply leb_refl | exact E].
  - split; [now right|]. split; [now apply leb_false | apply leb_refl].
Qed.

Lemma find_min_range : ∀ (a : ℕ → A) n m s,
  let r := find_min_index a m s n in
  r = m ∨ (s ≤ r ∧ r < s + n).
Proof.
  intros a n. induction n as [|n IH]; intros m s r; subst r; cbn [find_min_index].
  - now left.
  - destruct (find_min_step a m s) as (Hm' & _ & _).
    set (m' := if leb (a m) (a s) then m else s) in *.
    destruct (IH m' (s+1)); lia.
Qed.

Lemma find_min_le_start : ∀ (a : ℕ → A) n m s,
  a (find_min_index a m s n) ≼ a m.
Proof.
  intros a n. induction n as [|n IH]; intros m s; cbn [find_min_index].
  - apply leb_refl.
  - destruct (find_min_step a m s) as (_ & Hm'm & _).
    set (m' := if leb (a m) (a s) then m else s) in *.
    enough (a (find_min_index a m' (s+1) n) ≼ a m')
      by (apply leb_trans with (a m'); assumption).
    apply IH.
Qed.

Lemma find_min_le_window : ∀ (a : ℕ → A) n m s k,
  s ≤ k → k < s + n → a (find_min_index a m s n) ≼ a k.
Proof.
  intros a n. induction n as [|n IH]; intros m s k Hk1 Hk2; [lia|].
  cbn [find_min_index].
  destruct (find_min_step a m s) as (_ & _ & Hm's).
  set (m' := if leb (a m) (a s) then m else s) in *.
  destruct (Nat.eq_dec k s) as [->|Hks].
  - assert (a (find_min_index a m' (s+1) n) ≼ a m') by apply find_min_le_start.
    apply leb_trans with (a m'); assumption.
  - apply IH; lia.
Qed.

(* The start index is only replaced by a strictly smaller element. *)
Lemma find_min_moved : ∀ (a : ℕ → A) n m s,
  find_min_index a m s n ≠ m → a m ⋠ a (find_min_index a m s n).
Proof.
  intros a n. induction n as [|n IH]; intros m s Hr; cbn [find_min_index] in *;
    [congruence|].
  destruct (leb (a m) (a s)) eqn:E; [now apply IH|].
  pose proof (find_min_le_start a n s (s+1)) as Hs.
  destruct (leb (a m) (a (find_min_index a s (s+1) n))) eqn:E'; [|reflexivity].
  exfalso. assert (a m ≼ a s) by (eapply leb_trans; eassumption). congruence.
Qed.

(* Ties keep the earlier index, so the result is the first minimum: every
   earlier index of the window holds a strictly greater element. *)
Lemma find_min_first : ∀ (a : ℕ → A) n m s k,
  m < s → k = m ∨ (s ≤ k ∧ k < s + n) → k < find_min_index a m s n →
  a k ⋠ a (find_min_index a m s n).
Proof.
  intros a n. induction n as [|n IH]; intros m s k Hms Hk Hkr;
    cbn [find_min_index] in *; [lia|].
  destruct (leb (a m) (a s)) eqn:E.
  - (* [m] is kept: only [s] is not covered by the induction hypothesis. *)
    destruct (Nat.eq_dec k s) as [->|Hks]; [|apply IH; lia].
    assert (Hm : a m ⋠ a (find_min_index a m (s+1) n))
      by (apply find_min_moved; lia).
    destruct (leb (a s) (a (find_min_index a m (s+1) n))) eqn:E'; [|reflexivity].
    exfalso.
    assert (a m ≼ a (find_min_index a m (s+1) n)) by (eapply leb_trans; eassumption).
    congruence.
  - (* [s] is kept: only [m] is not covered by the induction hypothesis. *)
    destruct (Nat.eq_dec k m) as [->|Hkm]; [|apply IH; lia].
    pose proof (find_min_le_start a n s (s+1)) as Hs.
    destruct (leb (a m) (a (find_min_index a s (s+1) n))) eqn:E'; [|reflexivity].
    exfalso. assert (a m ≼ a s) by (eapply leb_trans; eassumption). congruence.
Qed.

(*********************************************************************)
(* sort_impl                                                         *)
(*********************************************************************)
Lemma sort_impl_frame : ∀ len (a : ℕ → A) i k,
  k < i ∨ i + len ≤ k → sort_impl a i len k = a k.
Proof.
  induction len as [|len IH]; intros a i k Hk; cbn [sort_impl]; [reflexivity|].
  set (j := find_min_index a i (i+1) len).
  assert (Hj : j = i ∨ (i+1 ≤ j ∧ j < i+1+len)) by apply find_min_range.
  rewrite IH by lia. unfold swap.
  destruct (Nat.eqb_spec k i); [lia|].
  destruct (Nat.eqb_spec k j); [lia|].
  reflexivity.
Qed.

(* A lower bound on the window survives sorting it. *)
Lemma sort_impl_lower : ∀ len (a : ℕ → A) i m,
  (∀ k, i ≤ k → k < i + len → m ≼ a k) →
  ∀ k, i ≤ k → k < i + len → m ≼ sort_impl a i len k.
Proof.
  induction len as [|len IH]; intros a i m Ha k Hk1 Hk2; [lia|].
  cbn [sort_impl].
  set (j := find_min_index a i (i+1) len).
  assert (Hj : j = i ∨ (i+1 ≤ j ∧ j < i+1+len)) by apply find_min_range.
  set (a' := swap a i j).
  (* The swap only moves values around inside the window. *)
  assert (Ha' : ∀ k', i ≤ k' → k' < i + S len → m ≼ a' k').
  { intros k' Hk1' Hk2'. unfold a', swap.
    destruct (Nat.eqb_spec k' i); [apply Ha; lia|].
    destruct (Nat.eqb_spec k' j); apply Ha; lia. }
  destruct (Nat.eq_dec k i) as [->|Hki].
  - rewrite sort_impl_frame by lia. apply Ha'; lia.
  - apply IH; [|lia|lia]. intros k' Hk1' Hk2'. apply Ha'; lia.
Qed.

Lemma sort_impl_sorted : ∀ len (a : ℕ → A) i x y,
  i ≤ x → x ≤ y → y < i + len →
  sort_impl a i len x ≼ sort_impl a i len y.
Proof.
  induction len as [|len IH]; intros a i x y Hx Hxy Hy; [lia|].
  cbn [sort_impl].
  set (j := find_min_index a i (i+1) len).
  set (a' := swap a i j).
  destruct (Nat.eq_dec x i) as [->|Hxi]; [|apply IH; lia].
  destruct (Nat.eq_dec y i) as [->|Hyi]; [apply leb_refl|].
  (* Position [i] holds the minimum [a j] and is left alone afterwards. *)
  assert (Hi : sort_impl a' (i+1) len i = a j).
  { rewrite sort_impl_frame by lia. unfold a', swap. now rewrite Nat.eqb_refl. }
  rewrite Hi.
  (* So it suffices that [a j] bounds the rest of the window of [a']. *)
  enough (Ha' : ∀ k, i+1 ≤ k → k < i+1+len → a j ≼ a' k)
    by (apply sort_impl_lower; [exact Ha' | lia | lia]).
  intros k Hk1 Hk2. unfold a', swap.
  destruct (Nat.eqb_spec k i); [lia|].
  destruct (Nat.eqb_spec k j).
  - apply find_min_le_start.
  - apply find_min_le_window; lia.
Qed.

Lemma sort_impl_perm : ∀ len (a : ℕ → A) i,
  ∃ p, permutation_until (i + len) p a (sort_impl a i len).
Proof.
  induction len as [|len IH]; intros a i; cbn [sort_impl].
  - exists (λ k, k). apply perm_id.
  - set (j := find_min_index a i (i+1) len).
    assert (Hj : j = i ∨ (i+1 ≤ j ∧ j < i+1+len)) by apply find_min_range.
    destruct (IH (swap a i j) (i+1)) as (q & Hq).
    replace (i + S len) with (i + 1 + len) by lia.
    exists (λ k, q (swap_idx i j k)).
    apply (perm_comp _ _ _ a (swap a i j)); [apply perm_swap; lia | exact Hq].
Qed.

(*********************************************************************)
(* Main theorem                                                      *)
(*********************************************************************)
Theorem sort_is_correct : sort_correct (A:=A) sort.
Proof.
  intros a len. unfold sort. split; [|split].
  - intros x y Hx Hy Hxy. apply sort_impl_sorted; lia.
  - exact (sort_impl_perm len a 0).
  - intros k Hk. symmetry. apply sort_impl_frame. lia.
Qed.

End Proofs.
