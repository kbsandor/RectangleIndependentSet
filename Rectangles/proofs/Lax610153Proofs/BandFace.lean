import Lax610153.Sweeps
import Lax610153Proofs.ChartMotion

/-!
# Sections of the open band along a sweep face
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps

private theorem interior_beyond {l r z : Point} (hz : z ∈ interior (band l r)) :
    l.1 < z.1 ∨ l.2 < z.2 := by
  by_contra h
  have hx := le_of_not_gt (fun e => h (Or.inl e))
  have hy := le_of_not_gt (fun e => h (Or.inr e))
  obtain ⟨ε, hε, room⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let p : Point := (z.1 - ε / 2, z.2 - ε / 2)
  have near : p ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have dist₁ : dist p.1 z.1 = ε / 2 := by
      rw [Real.dist_eq, show p.1 - z.1 = -(ε / 2) by dsimp [p]; ring,
        abs_neg, abs_of_nonneg (half_pos hε).le]
    have dist₂ : dist p.2 z.2 = ε / 2 := by
      rw [Real.dist_eq, show p.2 - z.2 = -(ε / 2) by dsimp [p]; ring,
        abs_neg, abs_of_nonneg (half_pos hε).le]
    rw [dist₁, dist₂, max_self]
    exact half_lt_self hε
  have hit := interior_subset (room near) |>.2.2.2.2
  rcases hit with h | h
  · exact (not_le_of_gt ((sub_lt_self z.1 (half_pos hε)).trans_le hx)) h.2
  · exact (not_le_of_gt ((sub_lt_self z.2 (half_pos hε)).trans_le hy)) h.2

private theorem interior_band_iff {l r z : Point} :
    z ∈ interior (band l r) ↔
      0 < z.1 ∧ 0 < z.2 ∧ z.1 < r.1 ∧ z.2 < r.2 ∧ (l.1 < z.1 ∨ l.2 < z.2) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy⟩ := band_inside h
    exact ⟨x, y, hx, hy, interior_beyond h⟩
  · rintro ⟨x, y, hx, hy, beyond⟩
    let O : Region := (Set.Ioo 0 r.1 ×ˢ Set.Ioo 0 r.2) ∩
      (Set.Ioi l.1 ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ioi l.2)
    have openO : IsOpen O :=
      (isOpen_Ioo.prod isOpen_Ioo).inter
        ((isOpen_Ioi.prod isOpen_univ).union (isOpen_univ.prod isOpen_Ioi))
    have sub : O ⊆ band l r := by
      rintro z ⟨⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩, h | h⟩
      · exact ⟨hx₀.le, hy₀.le, hx₁.le, hy₁.le, Or.inl ⟨h.1.trans hx₁, h.1.le⟩⟩
      · exact ⟨hx₀.le, hy₀.le, hx₁.le, hy₁.le, Or.inr ⟨h.2.trans hy₁, h.2.le⟩⟩
    apply interior_maximal sub openO
    refine ⟨⟨⟨x, hx⟩, y, hy⟩, ?_⟩
    exact beyond.imp (fun h => ⟨h, trivial⟩) (fun h => ⟨trivial, h⟩)

private theorem band_coords {l r z : Point} (v : Bool) :
    z ∈ interior (band l r) ↔
      0 < coord z v ∧ 0 < coord z (!v) ∧ coord z v < coord r v ∧
        coord z (!v) < coord r (!v) ∧ (coord l v < coord z v ∨ coord l (!v) < coord z (!v)) := by
  rw [interior_band_iff]
  cases v
  · simp only [coord, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    tauto
  · rfl

private theorem pair_coords (v : Bool) (x y : ℝ) :
    coord (pair v x y) v = x ∧ coord (pair v x y) (!v) = y := by
  cases v <;> exact ⟨rfl, rfl⟩

private theorem project_le {p q : Point} (h : p ≤ q) (v : Bool) : coord p v ≤ coord q v := by
  cases v
  · exact h.2
  · exact h.1

theorem face_interval {l r q : Point} (pos : 0 ≤ l.1 ∧ 0 ≤ l.2) (_hq : l ≤ q)
    (hr : q ≤ r) (v : Bool) (any : (interior (band l r) ∩ face q v).Nonempty) :
    ∃ b t : ℝ, b < t ∧
      (∀ u ∈ Set.Ioo b t, pair v (coord q v) u ∈ interior (band l r) ∩ face q v) ∧
      (∀ z ∈ interior (band l r) ∩ face q v, coord z (!v) ∈ Set.Icc b t) := by
  let b := if coord l v < coord q v then 0 else coord l (!v)
  let t := coord q (!v)
  have bNonneg : 0 ≤ b := by
    dsimp only [b]
    split
    · exact le_rfl
    · cases v
      · exact pos.1
      · exact pos.2
  have lower {z : Point} (hz : z ∈ interior (band l r) ∩ face q v) : b < coord z (!v) := by
    obtain ⟨_, positive, _, _, beyond⟩ := (band_coords v).mp hz.1
    have eq : coord z v = coord q v := hz.2.1
    rw [eq] at beyond
    by_cases lt : coord l v < coord q v
    · simpa [b, lt] using positive
    · simpa [b, lt] using beyond.resolve_left lt
  obtain ⟨z, hz⟩ := any
  have zNorm : coord z v = coord q v := hz.2.1
  obtain ⟨posN, _, boundN, _, _⟩ := (band_coords v).mp hz.1
  rw [zNorm] at posN boundN
  refine ⟨b, t, (lower hz).trans_le hz.2.2.2, ?_, ?_⟩
  · intro u hu
    obtain ⟨norm, tang⟩ := pair_coords v (coord q v) u
    have upos := bNonneg.trans_lt hu.1
    constructor
    · apply (band_coords v).mpr
      rw [norm, tang]
      refine ⟨posN, upos, boundN, hu.2.trans_le (project_le hr (!v)), ?_⟩
      by_cases lt : coord l v < coord q v
      · exact Or.inl lt
      · exact Or.inr (by simpa [b, lt] using hu.1)
    · exact ⟨norm, ⟨by rw [tang]; exact upos.le, by rw [tang]; exact hu.2.le⟩⟩
  · exact fun z hz => ⟨(lower hz).le, hz.2.2.2⟩

end Lax610153Proofs
