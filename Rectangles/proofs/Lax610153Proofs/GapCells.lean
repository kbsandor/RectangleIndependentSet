import Lax610153Proofs.SweepTheorem

namespace Lax610153Proofs

/-- The finite cells between a set of interior breakpoints cover the closed
interval and telescope any set-valued operation additive under subdivision. -/
theorem gap_cells {a b : ℝ} (ab : a < b) {G : Set ℝ} (fin : G.Finite)
    (sub : G ⊆ Set.Ioo a b) :
    ∃ I : Set (ℝ × ℝ), I.Finite ∧ I.ncard ≤ G.ncard + 1 ∧
      (∀ z ∈ I, a ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b ∧ z.1 ∈ insert a G ∧
        z.2 ∈ insert b G ∧ Disjoint (Set.Ioo z.1 z.2) G) ∧
      (∀ z ∈ I, ∀ w ∈ I, z ≠ w → z.2 ≤ w.1 ∨ w.2 ≤ z.1) ∧
      (∀ t ∈ Set.Icc a b, ∃ z ∈ I, t ∈ Set.Icc z.1 z.2) ∧
      (∀ {α : Type} (R : ℝ → ℝ → Set α),
        (∀ u v w : ℝ, a ≤ u → u ≤ v → v ≤ w → w ≤ b → R u v ∪ R v w = R u w) →
        (⋃ z ∈ I, R z.1 z.2) = R a b) := by
  rcases G.eq_empty_or_nonempty with empty | some
  · subst G
    refine ⟨{(a, b)}, Set.finite_singleton _, by simp, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨le_rfl, ab, le_rfl, Set.mem_insert _ _, Set.mem_insert _ _, disjoint_bot_right⟩
    · intro z hz w hw ne
      obtain rfl := Set.mem_singleton_iff.mp hz
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact (ne rfl).elim
    · exact fun t ht => ⟨(a, b), Set.mem_singleton _, ht⟩
    · intro α R _
      simp
  · obtain ⟨c, hc, least⟩ := Set.exists_min_image G id fin some
    have ac : a < c := (sub hc).1
    have cb : c < b := (sub hc).2
    let H := G \ {c}
    have subH : H ⊆ Set.Ioo c b := by
      intro x hx
      exact ⟨lt_of_le_of_ne (least x hx.1) (Ne.symm (Set.notMem_singleton_iff.mp hx.2)),
        (sub hx.1).2⟩
    have countH : H.ncard + 1 = G.ncard := Set.ncard_sdiff_singleton_add_one hc fin
    obtain ⟨J, finJ, countJ, validJ, apartJ, coverJ, unionJ⟩ :=
      gap_cells cb (G := H) fin.sdiff subH
    refine ⟨insert (a, c) J, finJ.insert _, ?_, ?_, ?_, ?_, ?_⟩
    · calc
        (insert (a, c) J).ncard ≤ J.ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ G.ncard + 1 := Nat.add_le_add_right (countH ▸ countJ) _
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · refine ⟨le_rfl, ac, cb.le, Set.mem_insert _ _, Set.mem_insert_of_mem _ hc, ?_⟩
        exact Set.disjoint_left.mpr fun _ h hx => (not_lt_of_ge (least _ hx)) h.2
      · obtain ⟨cz, zw, wb, low, high, gap⟩ := validJ z hz
        refine ⟨ac.le.trans cz, zw, wb, ?_, ?_, ?_⟩
        · rcases Set.mem_insert_iff.mp low with eq | mem
          · exact Set.mem_insert_of_mem _ (eq ▸ hc)
          · exact Set.mem_insert_of_mem _ mem.1
        · rcases Set.mem_insert_iff.mp high with eq | mem
          · exact Set.mem_insert_iff.mpr (Or.inl eq)
          · exact Set.mem_insert_of_mem _ mem.1
        · apply Set.disjoint_left.mpr
          intro x hx hxG
          have nc : x ∉ ({c} : Set ℝ) :=
            Set.notMem_singleton_iff.mpr (ne_of_gt (cz.trans_lt hx.1))
          exact Set.disjoint_left.mp gap hx ⟨hxG, nc⟩
    · intro z hz w hw ne
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact (ne rfl).elim
        · exact Or.inl (validJ w hw).1
      · rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inr (validJ z hz).1
        · exact apartJ z hz w hw ne
    · intro t ht
      by_cases tc : t ≤ c
      · exact ⟨(a, c), Set.mem_insert _ _, ⟨ht.1, tc⟩⟩
      · obtain ⟨z, hz, middle⟩ := coverJ t ⟨(lt_of_not_ge tc).le, ht.2⟩
        exact ⟨z, Set.mem_insert_of_mem _ hz, middle⟩
    · intro α R glue
      have tail := unionJ R (fun u v w cu uv vw wb => glue u v w (ac.le.trans cu) uv vw wb)
      rw [Set.biUnion_insert, tail]
      exact glue a c b le_rfl ac.le cb.le le_rfl
termination_by G.ncard
decreasing_by
  change H.ncard < G.ncard
  omega

end Lax610153Proofs
