import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.OrdConnected

namespace Lax610153Proofs

private theorem sorted_mark_order {ι α : Type} [LinearOrder α] (M : Finset ι)
    (f : ι → α) :
    ∃ e : Fin M.card ≃ (↑M : Set ι), Monotone (fun i => f (e i)) := by
  let cmp (i j : ι) : Bool := decide (f i ≤ f j)
  let l := M.toList.mergeSort cmp
  have perm : l.Perm M.toList := List.mergeSort_perm _ _
  have length : l.length = M.card := perm.length_eq.trans M.length_toList
  have member (i : Fin l.length) : l.get i ∈ M :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.get_mem _ _))
  let get (i : Fin l.length) : (↑M : Set ι) := ⟨l.get i, member i⟩
  have nodup : l.Nodup := perm.nodup_iff.mpr M.nodup_toList
  have bijective : Function.Bijective get := by
    refine ⟨fun i j eq => nodup.injective_get (congrArg Subtype.val eq), ?_⟩
    intro i
    obtain ⟨j, eq⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (Finset.mem_toList.mpr i.property))
    exact ⟨j, Subtype.ext eq⟩
  have ordered : l.Pairwise (fun i j => f i ≤ f j) := by
    have trans (i j k : ι) (ij : cmp i j = true) (jk : cmp j k = true) : cmp i k = true :=
      decide_eq_true ((of_decide_eq_true ij).trans (of_decide_eq_true jk))
    have total (i j : ι) : (cmp i j || cmp j i) = true := by
      rcases le_total (f i) (f j) with h | h
      · simp [cmp, h]
      · simp [cmp, h]
    simpa [cmp] using List.pairwise_mergeSort trans total M.toList
  let e := (Fin.castOrderIso length.symm).toEquiv.trans (Equiv.ofBijective get bijective)
  refine ⟨e, fun i j hij => ?_⟩
  change f (l.get (Fin.cast length.symm i)) ≤ f (l.get (Fin.cast length.symm j))
  exact ordered.rel_get_of_le hij

private theorem next_marked_rank {G a b : ℕ} (hG : 0 < G) (h : G ≤ b + 1 - a) :
    a ≤ (a / G + 1) * G - 1 ∧ (a / G + 1) * G - 1 ≤ b := by
  have divmod := Nat.div_add_mod a G
  have remainder := Nat.mod_lt a hG
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / G) G]
  omega

/-- Cut at every `G`th mark in event order and keep just one cut at each
chosen event. Any family lying strictly on one side of each cut has fewer
than `G` marks, including when every cut lies on the same side. -/
theorem mark_selection_separated {ι α : Type} [LinearOrder α] (M : Finset ι)
    (f : ι → α) {G : ℕ} (hG : 0 < G) :
    ∃ U : Finset α, (∀ u ∈ U, ∃ i ∈ M, f i = u) ∧ G * U.card ≤ M.card ∧
      ∀ T : Finset ι, T ⊆ M →
        (∀ u ∈ U, (∀ i ∈ T, f i < u) ∨ (∀ i ∈ T, u < f i)) → T.card < G := by
  classical
  obtain ⟨e, order⟩ := sorted_mark_order M f
  let K := Finset.Icc 1 (M.card / G)
  let cutRank (k : (↑K : Set ℕ)) : Fin M.card :=
    ⟨k.val * G - 1, by
      obtain ⟨positive, bound⟩ := Finset.mem_Icc.mp k.property
      have nonzero := Nat.mul_pos (by omega : 0 < k.val) hG
      have inside := (Nat.le_div_iff_mul_le hG).mp bound
      omega⟩
  let cut (k : (↑K : Set ℕ)) := f (e (cutRank k))
  let U := K.attach.image cut
  refine ⟨U, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨e (cutRank k), (e (cutRank k)).property, rfl⟩
  · have count : U.card ≤ M.card / G :=
      Finset.card_image_le.trans (by simp [K])
    exact (Nat.mul_le_mul_left _ count).trans (Nat.mul_div_le _ _)
  · intro T subset separated
    by_contra! many
    let rank (i : (↑T : Set ι)) := (e.symm ⟨i, subset i.property⟩).val
    let R := T.attach.image rank
    have rankValue (i : (↑T : Set ι)) :
        f (e (e.symm ⟨i, subset i.property⟩)) = f i := by simp
    have exactCount : R.card = T.card := by
      rw [Finset.card_image_of_injective, Finset.card_attach]
      intro i j equal
      have eq : e.symm ⟨i.val, subset i.property⟩ = e.symm ⟨j.val, subset j.property⟩ :=
        Fin.ext equal
      exact Subtype.ext (congrArg (fun x : (↑M : Set ι) => x.val) (e.symm.injective eq))
    have nonempty : R.Nonempty := Finset.card_pos.mp (by rw [exactCount]; omega)
    let a := R.min' nonempty
    let b := R.max' nonempty
    have rangeCount : R.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card (fun x hx => Finset.mem_Icc.mpr ⟨R.min'_le x hx, R.le_max' x hx⟩)
    have length : G ≤ b + 1 - a := by omega
    obtain ⟨lower, upper⟩ := next_marked_rank hG length
    obtain ⟨i, _, first⟩ := Finset.mem_image.mp (R.min'_mem nonempty)
    obtain ⟨j, _, last⟩ := Finset.mem_image.mp (R.max'_mem nonempty)
    change rank i = a at first
    change rank j = b at last
    have lastBound : b < M.card := by
      rw [← last]
      exact (e.symm ⟨j, subset j.property⟩).isLt
    have within : a / G + 1 ∈ K := by
      apply Finset.mem_Icc.mpr
      refine ⟨Nat.succ_pos _, (Nat.le_div_iff_mul_le hG).mpr ?_⟩
      omega
    let k : (↑K : Set ℕ) := ⟨a / G + 1, within⟩
    have lower' : e.symm ⟨i, subset i.property⟩ ≤ cutRank k := by
      change rank i ≤ (a / G + 1) * G - 1
      exact first.symm ▸ lower
    have upper' : cutRank k ≤ e.symm ⟨j, subset j.property⟩ := by
      change (a / G + 1) * G - 1 ≤ rank j
      exact last.symm ▸ upper
    have chosen : cut k ∈ U := Finset.mem_image.mpr ⟨k, Finset.mem_attach _ _, rfl⟩
    rcases separated (cut k) chosen with before | after
    · exact (not_lt_of_ge ((order upper').trans_eq (rankValue j))) (before j j.property)
    · exact (not_lt_of_ge ((rankValue i).symm.trans_le (order lower'))) (after i i.property)

/-- Any order-connected interval of events that avoids the chosen cuts
contains fewer than `G` marks. Marks with tied events are counted with
their multiplicities, and every mark tied at a cut is excluded. -/
theorem mark_selection {ι α : Type} [LinearOrder α] (M : Finset ι) (f : ι → α)
    {G : ℕ} (hG : 0 < G) :
    ∃ U : Finset α, (∀ u ∈ U, ∃ i ∈ M, f i = u) ∧ G * U.card ≤ M.card ∧
      ∀ J : Set α, J.OrdConnected → (∀ u ∈ U, u ∉ J) →
        ∀ T : Finset ι, T ⊆ M → (∀ i ∈ T, f i ∈ J) → T.card < G := by
  obtain ⟨U, support, count, gap⟩ := mark_selection_separated M f hG
  refine ⟨U, support, count, fun J connected avoid T subset inside => gap T subset ?_⟩
  intro u hu
  by_cases before : ∀ i ∈ T, f i < u
  · exact Or.inl before
  · push Not at before
    obtain ⟨i, hi, above⟩ := before
    exact Or.inr (fun j hj => lt_of_not_ge (fun below =>
      avoid u hu (connected.out (inside j hj) (inside i hi) ⟨below, above⟩)))

end Lax610153Proofs
