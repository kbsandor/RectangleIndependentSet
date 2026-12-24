import Lax610153Proofs.SweepTheorem

namespace Lax610153Proofs

private theorem finite_gap_right {γ : Type} [LinearOrder γ] [DenselyOrdered γ] [NoMaxOrder γ]
    {F : Set γ} (fin : F.Finite) (x : γ) :
    ∃ g, x < g ∧ g ∉ F ∧ ∀ y ∈ F, x < y → g < y := by
  let above := F ∩ Set.Ioi x
  rcases above.eq_empty_or_nonempty with empty | nonempty
  · obtain ⟨g, hg⟩ := exists_gt x
    have none {y : γ} (hy : y ∈ F) (xy : x < y) : False := by
      have mem : y ∈ above := ⟨hy, xy⟩
      rw [empty] at mem
      exact mem
    exact ⟨g, hg, fun h => none h hg, fun _ hy xy => (none hy xy).elim⟩
  · obtain ⟨z, hz, least⟩ := above.exists_min_image id
      (fin.subset Set.inter_subset_left) nonempty
    obtain ⟨g, hg, gz⟩ := exists_between hz.2
    refine ⟨g, hg, ?_, ?_⟩
    · intro h
      exact (not_le_of_gt gz) (least g ⟨h, hg⟩)
    · exact fun y hy xy => gz.trans_le (least y ⟨hy, xy⟩)

theorem run_gaps {α β : Type} {S : Set α} (fin : S.Finite) (port : α → β)
    (H : α → Set ℝ) (interval : ∀ i ∈ S, ∃ a b, a ≤ b ∧ H i = Set.Icc a b)
    (dis : ∀ i ∈ S, ∀ j ∈ S, port i = port j → i ≠ j → Disjoint (H i) (H j))
    {X E : Set ℝ} (xf : X.Finite) (ef : E.Finite) (_sub : X ⊆ E) :
    ∃ G : Set ℝ, G.Finite ∧ G.ncard ≤ S.ncard + 2 * X.ncard ∧ Disjoint G E ∧
      (∀ i ∈ S, ∀ j ∈ S, port i = port j → i ≠ j → ∀ t ∈ H i, ∀ u ∈ H j,
        t < u → ∃ g ∈ G, t < g ∧ g < u) ∧
      (∀ t ∈ X, ∀ u ∈ E, t ≠ u → ∃ g ∈ G, g ∈ Set.Ioo (min t u) (max t u)) := by
  classical
  choose! a b size bounds using interval
  let stops := E ∪ a '' S
  have finStops : stops.Finite := ef.union (fin.image a)
  choose! next next_pos next_free next_lt using fun x : ℝ => finite_gap_right finStops x
  have previous (x : ℝ) : ∃ g : ℝ, g < x ∧ g ∉ E ∧ ∀ y ∈ E, y < x → y < g :=
    finite_gap_right (γ := ℝᵒᵈ) ef x
  choose! prev prev_pos prev_free prev_lt using previous
  let runCuts := (fun i => next (b i)) '' S
  let eventRight := next '' X
  let eventLeft := prev '' X
  let G := runCuts ∪ (eventRight ∪ eventLeft)
  have finiteG : G.Finite := (fin.image _).union ((xf.image _).union (xf.image _))
  have cardG : G.ncard ≤ S.ncard + 2 * X.ncard := by
    have runBound : runCuts.ncard ≤ S.ncard := Set.ncard_image_le fin
    have rightBound : eventRight.ncard ≤ X.ncard := Set.ncard_image_le xf
    have leftBound : eventLeft.ncard ≤ X.ncard := Set.ncard_image_le xf
    have unionRun := Set.ncard_union_le runCuts (eventRight ∪ eventLeft)
    have unionEvent := Set.ncard_union_le eventRight eventLeft
    change (runCuts ∪ (eventRight ∪ eventLeft)).ncard ≤ _
    omega
  refine ⟨G, finiteG, cardG, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro _ (⟨i, _, rfl⟩ | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) hE
    · exact next_free (b i) (Or.inl hE)
    · exact next_free x (Or.inl hE)
    · exact prev_free x hE
  · intro i hi j hj same ne t ht u hu lt
    have inI : t ∈ Set.Icc (a i) (b i) := bounds i hi ▸ ht
    have inJ : u ∈ Set.Icc (a j) (b j) := bounds j hj ▸ hu
    have gap : b i < a j := by
      by_contra noGap
      have ji : a j ≤ b i := le_of_not_gt noGap
      have ij : a i ≤ b j := inI.1.trans (lt.le.trans inJ.2)
      have inFirst : max (a i) (a j) ∈ H i := by
        rw [bounds i hi]
        exact ⟨le_max_left _ _, max_le (size i hi) ji⟩
      have inSecond : max (a i) (a j) ∈ H j := by
        rw [bounds j hj]
        exact ⟨le_max_right _ _, max_le ij (size j hj)⟩
      exact Set.disjoint_left.mp (dis i hi j hj same ne) inFirst inSecond
    have stop : a j ∈ stops := Or.inr ⟨j, hj, rfl⟩
    exact ⟨next (b i), Or.inl ⟨i, hi, rfl⟩, inI.2.trans_lt (next_pos _),
      (next_lt _ _ stop gap).trans_le inJ.1⟩
  · intro t ht u hu ne
    rcases ne.lt_or_gt with lt | gt
    · refine ⟨next t, Or.inr (Or.inl ⟨t, ht, rfl⟩), ?_⟩
      rw [min_eq_left lt.le, max_eq_right lt.le]
      exact ⟨next_pos t, next_lt t u (Or.inl hu) lt⟩
    · refine ⟨prev t, Or.inr (Or.inr ⟨t, ht, rfl⟩), ?_⟩
      rw [min_eq_right gt.le, max_eq_left gt.le]
      exact ⟨prev_lt t u hu gt, prev_pos t⟩

end Lax610153Proofs
