import Lax610153.Regions
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs

open Lax610153.Regions Lax610153.Ranking Lax610153.Definitions

private theorem uniform_radius {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i, δ ≤ f i := by
  classical
  have h : ∀ s : Finset ι, ∃ δ > 0, ∀ i ∈ s, δ ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨δ, hδ, hδs⟩ := ih
      refine ⟨min δ (f i), lt_min hδ (hf i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδs j hj)
  obtain ⟨δ, hδ, hbound⟩ := h Finset.univ
  exact ⟨δ, hδ, fun i => hbound i (Finset.mem_univ _)⟩

private theorem offset_cut {p t e : ℝ} (ht : 0 < t) (h : t < |p - e|) (side : Bool) :
    (offset p t side < e ↔ p < e) ∧ (e < offset p t side ↔ e < p) := by
  rcases le_total p e with hpe | hep
  · rw [abs_of_nonpos (sub_nonpos.mpr hpe)] at h
    have hlt : p < e := by linarith
    have hoff : offset p t side < e := by
      cases side <;> simp [offset] <;> linarith
    exact ⟨iff_of_true hoff hlt, iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt)⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hep)] at h
    have hlt : e < p := by linarith
    have hoff : e < offset p t side := by
      cases side <;> simp [offset] <;> linarith
    exact ⟨iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt), iff_of_true hoff hlt⟩

private theorem interval_offsets {k : ℕ} (B : Fin k → Interval ℝ) (p : ℝ)
    (hp : ∀ i, p ≠ (B i).lo ∧ p ≠ (B i).hi) :
    ∃ δ > 0, ∀ i t, t ∈ Set.Ioo 0 δ →
      (offset p t true ∈ Set.Icc (B i).lo (B i).hi ↔
        offset p t false ∈ Set.Icc (B i).lo (B i).hi) := by
  obtain ⟨δ, hδ, h⟩ := uniform_radius
    (fun i => min |p - (B i).lo| |p - (B i).hi|)
    (fun i => lt_min (abs_pos.mpr (sub_ne_zero.mpr (hp i).1))
      (abs_pos.mpr (sub_ne_zero.mpr (hp i).2)))
  refine ⟨δ, hδ, ?_⟩
  intro i t ht
  have hlo : t < |p - (B i).lo| := ht.2.trans_le ((h i).trans (min_le_left _ _))
  have hhi : t < |p - (B i).hi| := ht.2.trans_le ((h i).trans (min_le_right _ _))
  have hmem (side : Bool) :
      offset p t side ∈ Set.Icc (B i).lo (B i).hi ↔ p ∈ Set.Icc (B i).lo (B i).hi := by
    simpa only [Set.mem_Icc, not_lt] using
      and_congr (not_congr (offset_cut ht.1 hlo side).1) (not_congr (offset_cut ht.1 hhi side).2)
  exact (hmem true).trans (hmem false).symm

private theorem quadrant_congr_near {P : Region} {p : Point} {δ : ℝ}
    {r u r' u' : Bool} (hδ : 0 < δ)
    (h : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      (offset p.1 x r, offset p.2 y u) ∈ P ↔ (offset p.1 x r', offset p.2 y u') ∈ P) :
    quadrant P p r u ↔ quadrant P p r' u' := by
  have transfer {s t s' t' : Bool}
      (hmap : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
        (offset p.1 x s, offset p.2 y t) ∈ P → (offset p.1 x s', offset p.2 y t') ∈ P)
      (hq : quadrant P p s t) : quadrant P p s' t' := by
    obtain ⟨ε, hε, hq⟩ := hq
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx y hy
    have toδ {v : ℝ} (hv : v ∈ Set.Ioo 0 (min δ ε)) : v ∈ Set.Ioo 0 δ :=
      ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩
    have toε {v : ℝ} (hv : v ∈ Set.Ioo 0 (min δ ε)) : v ∈ Set.Ioo 0 ε :=
      ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
    exact hmap x (toδ hx) y (toδ hy) (hq x (toε hx) y (toε hy))
  exact ⟨transfer (fun x hx y hy => (h x hx y hy).mp),
    transfer (fun x hx y hy => (h x hx y hy).mpr)⟩

theorem corners_grid {k : ℕ} (A : Fin k → Box ℝ) {z : Point × Bool}
    (hz : z ∈ corners (⋃ i, boxSet (A i))) :
    (∃ i, z.1.1 = (A i).x.lo ∨ z.1.1 = (A i).x.hi) ∧
      (∃ i, z.1.2 = (A i).y.lo ∨ z.1.2 = (A i).y.hi) := by
  constructor
  · by_contra hn
    obtain ⟨δ, hδ, h⟩ := interval_offsets (fun i => (A i).x) z.1.1
      (fun i => not_or.mp (fun hi => hn ⟨i, hi⟩))
    have hq (b : Bool) : quadrant (⋃ i, boxSet (A i)) z.1 true b ↔
        quadrant (⋃ i, boxSet (A i)) z.1 false b := by
      refine quadrant_congr_near hδ ?_
      intro x hx y _
      simp only [Set.mem_iUnion, boxSet, Set.mem_prod]
      exact exists_congr (fun i => and_congr_left' (h i x hx))
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (hq true), propext (hq false)] at hz
    simp at hz
  · by_contra hn
    obtain ⟨δ, hδ, h⟩ := interval_offsets (fun i => (A i).y) z.1.2
      (fun i => not_or.mp (fun hi => hn ⟨i, hi⟩))
    have hq (b : Bool) : quadrant (⋃ i, boxSet (A i)) z.1 b true ↔
        quadrant (⋃ i, boxSet (A i)) z.1 b false := by
      refine quadrant_congr_near hδ ?_
      intro x _ y hy
      simp only [Set.mem_iUnion, boxSet, Set.mem_prod]
      exact exists_congr (fun i => and_congr_right' (h i y hy))
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (hq true), propext (hq false)] at hz
    tauto

theorem corners_finite {P : Region} (h : IsRegion P) : (corners P).Finite := by
  obtain ⟨k, A, _, rfl⟩ := h
  let X : Set ℝ := Set.range (fun i : Fin k => (A i).x.lo) ∪ Set.range (fun i : Fin k => (A i).x.hi)
  let Y : Set ℝ := Set.range (fun i : Fin k => (A i).y.lo) ∪ Set.range (fun i : Fin k => (A i).y.hi)
  have hX : X.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hY : Y.Finite := (Set.finite_range _).union (Set.finite_range _)
  apply ((hX.prod hY).prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
  intro z hz
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := corners_grid A hz
  exact ⟨⟨hi.imp (fun h => ⟨i, h.symm⟩) (fun h => ⟨i, h.symm⟩),
    hj.imp (fun h => ⟨j, h.symm⟩) (fun h => ⟨j, h.symm⟩)⟩, Set.mem_univ _⟩

/-- With all input sides on a grid, at most two incidences occur at
each crossing. Points where the boundary continues straight count zero. -/
theorem grid_bound {k : ℕ} (A : Fin k → Box ℝ) (X Y : Finset ℝ)
    (hx : ∀ i, (A i).x.lo ∈ X ∧ (A i).x.hi ∈ X)
    (hy : ∀ i, (A i).y.lo ∈ Y ∧ (A i).y.hi ∈ Y) :
    sides (⋃ i, boxSet (A i)) ≤ X.card * Y.card * 2 := by
  let grid := ((X : Set ℝ) ×ˢ (Y : Set ℝ)) ×ˢ (Set.univ : Set Bool)
  have hg : grid.Finite := (X.finite_toSet.prod Y.finite_toSet).prod Set.finite_univ
  have sub : corners (⋃ i, boxSet (A i)) ⊆ grid := by
    intro z hz
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := corners_grid A hz
    refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
    · exact hi.elim (fun h => h.symm ▸ (hx i).1) (fun h => h.symm ▸ (hx i).2)
    · exact hj.elim (fun h => h.symm ▸ (hy j).1) (fun h => h.symm ▸ (hy j).2)
  exact (Set.ncard_le_ncard sub hg).trans (by simp [grid, Set.ncard_prod])

end Lax610153Proofs
