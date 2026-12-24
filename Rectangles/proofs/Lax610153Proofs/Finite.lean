import Lax610153.DynamicProgram

/- A deterministic solution of the finite recurrence, together with the
two inequalities needed to compare it to a geometric dissection. -/

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

theorem mem_states {X : Family n} :
    X ∈ states D ↔ (∃ j, (X, j) ∈ D) ∧ X ≠ ∅ := by
  simp [states]

theorem mem_costs {X : Family n} {j : ℕ} :
    j ∈ costs D X ↔ (X, j) ∈ D := by
  simp [costs]

theorem cost_minimum {X : Family n} {j : ℕ} (h : (X, j) ∈ D) :
    (X, cost D X) ∈ D ∧ cost D X ≤ j := by
  have hj := (mem_costs D).mpr h
  have hn : (costs D X).Nonempty := ⟨j, hj⟩
  rw [cost, dif_pos hn]
  exact ⟨(mem_costs D).mp (min'_mem _ hn), min'_le _ _ hj⟩

theorem mem_transitions {X : Family n} {C : Finset (Family n)} :
    C ∈ transitions D W G X ↔ C ⊆ states D ∧ Admissible D W G X C := by
  rw [transitions, mem_filter, mem_powerset]

theorem best_spec {F : Finset (Family n)} (h : F.Nonempty) :
    best w F ∈ F ∧ ∀ S ∈ F, weight w S ≤ weight w (best w F) := by
  have hm := Finset.max'_mem (F.image (key w)) (h.image _)
  obtain ⟨T, ht, he⟩ := Finset.mem_image.mp hm
  have chosen : best w F = T := by
    rw [best, dif_pos h, ← he]
    exact Finset.sort_toFinset _ _
  rw [chosen]
  refine ⟨ht, fun S hs => ?_⟩
  have hk : key w S ≤ key w T := by
    rw [he]
    exact le_max' _ _ (mem_image_of_mem _ hs)
  exact (Prod.Lex.toLex_le_toLex'.mp hk).1

theorem exhaustive_spec : (G.IsIndepSet (exhaustive G w)) ∧
    ∀ S : Family n, G.IsIndepSet S → weight w S ≤ weight w (exhaustive G w) := by
  let F := (univ : Family n).powerset.filter fun S : Family n => G.IsIndepSet S
  have hm (S : Family n) : S ∈ F ↔ G.IsIndepSet S := by
    simp [F]
  have hn : F.Nonempty := ⟨∅, (hm ∅).mpr (by simp [SimpleGraph.IsIndepSet])⟩
  have hs := best_spec w hn
  exact ⟨(hm _).mp hs.1, fun S hi => hs.2 S ((hm S).mpr hi)⟩

theorem solve_eq (X : Family n) :
    solve D W G w X = best w (choices D W G X (solve D W G w)) := by
  unfold solve
  rw [Finset.strongInduction_eq]
  apply congrArg (best w)
  unfold choices
  apply congrArg (fun F : Finset (Family n) => X.image (fun i => ({i} : Family n)) ∪ F)
  apply Finset.image_congr
  intro C hc
  apply Finset.biUnion_congr rfl
  intro Y hy
  exact dif_pos (((mem_transitions D W G).mp hc).2.2.1 Y hy)

private theorem choices_nonempty {X : Family n} (hx : X.Nonempty) :
    (choices D W G X (solve D W G w)).Nonempty :=
  (hx.image (fun i => ({i} : Family n))).mono subset_union_left

/-- All solutions, including the empty default, are independent subsets. -/
theorem solve_sound (X : Family n) :
    solve D W G w X ⊆ X ∧ G.IsIndepSet (solve D W G w X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [solve_eq]
    by_cases h : (choices D W G X (solve D W G w)).Nonempty
    · have hbest := (best_spec w h).1
      generalize best w (choices D W G X (solve D W G w)) = S at hbest ⊢
      rcases mem_union.mp hbest with hs | hs
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact ⟨singleton_subset_iff.mpr hi, by simp [SimpleGraph.IsIndepSet]⟩
      · obtain ⟨C, hc, rfl⟩ := mem_image.mp hs
        obtain ⟨_, _, child, pair, _⟩ := (mem_transitions D W G).mp hc
        have sub (Y) (hy : Y ∈ C) := (ih Y (child Y hy)).1
        refine ⟨biUnion_subset.mpr (fun Y hy => (sub Y hy).trans (child Y hy).1), ?_⟩
        intro i hi j hj ne
        obtain ⟨Y, hy, hi⟩ := mem_biUnion.mp hi
        obtain ⟨Z, hz, hj⟩ := mem_biUnion.mp hj
        by_cases eq : Y = Z
        · subst Z
          exact (ih Y (child Y hy)).2 hi hj ne
        · exact (pair hy hz eq).2 i (sub Y hy hi) j (sub Z hz hj)
    · rw [best, dif_neg h]
      simp [SimpleGraph.IsIndepSet]

theorem solve_singleton {X : Family n} {i : Fin n} (hi : i ∈ X) :
    weight w {i} ≤ weight w (solve D W G w X) := by
  have h := best_spec w (choices_nonempty D W G w ⟨i, hi⟩)
  rw [solve_eq]
  exact h.2 _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hi)))

theorem solve_children {X : Family n} {C : Finset (Family n)}
    (hc : C ∈ transitions D W G X) :
    (∑ Y ∈ C, weight w (solve D W G w Y)) ≤ weight w (solve D W G w X) := by
  have hm : C.biUnion (solve D W G w) ∈ choices D W G X (solve D W G w) :=
    mem_union.mpr (Or.inr (mem_image_of_mem _ hc))
  have hd : (C : Set (Family n)).PairwiseDisjoint (solve D W G w) := by
    intro Y hy Z hz ne
    have pair := ((mem_transitions D W G).mp hc).2.2.2.1
    exact (pair hy hz ne).1.mono (solve_sound D W G w Y).1 (solve_sound D W G w Z).1
  have h := (best_spec w ⟨_, hm⟩).2 _ hm
  rw [← solve_eq] at h
  unfold weight at h ⊢
  rw [sum_biUnion hd] at h
  exact h

/-- Non-strict inclusion is enough for comparison. An equal child is
the only nonempty child and uses the same table entry. -/
theorem compare_children {X : Family n} {C : Finset (Family n)}
    (hw : ∀ i, 0 ≤ w i) (hs : C ⊆ states D) (sub : ∀ Y ∈ C, Y ⊆ X)
    (pair : (C : Set (Family n)).Pairwise (Compatible G))
    (budget : (∑ Y ∈ C, cost D Y) ≤ W) :
    (∑ Y ∈ C, weight w (solve D W G w Y)) ≤ weight w (solve D W G w X) := by
  rcases C.eq_empty_or_nonempty with h | hn
  · rw [h, sum_empty]
    exact sum_nonneg (fun i _ => hw i)
  by_cases hx : X ∈ C
  · have only : C = {X} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, fun Y hy => ?_⟩
      by_contra ne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr ((mem_states D).mp (hs hy)).2
      exact disjoint_left.mp (pair hy hx ne).1 hi (sub Y hy hi)
    rw [only, sum_singleton]
  · apply solve_children
    apply (mem_transitions D W G).mpr
    exact ⟨hs, hn, fun Y hy => Finset.ssubset_iff_subset_ne.mpr
      ⟨sub Y hy, fun eq => hx (eq ▸ hy)⟩, pair, budget⟩

end Lax610153Proofs
