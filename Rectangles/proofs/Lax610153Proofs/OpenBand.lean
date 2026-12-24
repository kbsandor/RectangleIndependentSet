import Lax610153Proofs.BentTime

/-!
# Interior bands and containment of the sticks swept between two times
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps

private theorem lower_corner_excluded {l r z : Point} (hz : z ∈ interior (band l r)) :
    l.1 < z.1 ∨ l.2 < z.2 := by
  by_contra h
  have hx := le_of_not_gt (fun e => h (Or.inl e))
  have hy := le_of_not_gt (fun e => h (Or.inr e))
  obtain ⟨ε, hε, room⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let p : Point := (z.1 - ε / 2, z.2 - ε / 2)
  have near : p ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    have one (x : ℝ) : dist (x - ε / 2) x = ε / 2 := by
      rw [Real.dist_eq, show x - ε / 2 - x = -(ε / 2) by ring,
        abs_neg, abs_of_nonneg (half_pos hε).le]
    change max (dist (z.1 - ε / 2) z.1) (dist (z.2 - ε / 2) z.2) < ε
    rw [one, one, max_self]
    exact half_lt_self hε
  rcases (interior_subset (room near)).2.2.2.2 with h | h
  · exact (not_le_of_gt ((sub_lt_self z.1 (half_pos hε)).trans_le hx)) h.2
  · exact (not_le_of_gt ((sub_lt_self z.2 (half_pos hε)).trans_le hy)) h.2

theorem open_band {l r z : Point} (_h : l ≤ r) (_pos : 0 ≤ l.1 ∧ 0 ≤ l.2) :
    z ∈ interior (band l r) ↔
      0 < z.1 ∧ 0 < z.2 ∧ z.1 < r.1 ∧ z.2 < r.2 ∧ (l.1 < z.1 ∨ l.2 < z.2) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy⟩ := band_inside h
    exact ⟨x, y, hx, hy, lower_corner_excluded h⟩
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

theorem band_apart {l r q s : Point} (h : l ≤ r) (_hq : q ≤ s)
    (p : 0 ≤ l.1 ∧ 0 ≤ l.2) (hs : r ≤ q) : Disjoint (interior (band l r)) (band q s) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨_, _, x, y, _⟩ := (open_band h p).mp hz
  rcases hz'.2.2.2.2 with qx | qy
  · exact x.not_ge (hs.1.trans qx.2)
  · exact y.not_ge (hs.2.trans qy.2)

private theorem clip_beyond {l r y h : ℝ} (room : h < r) (beyond : h < y) :
    h < clip l r y :=
  (lt_min beyond room).trans_le (le_max_right _ _)

theorem stick_slice {l r : Point} {f : ℝ ≃o ℝ} {v : Bool} {x h s t : ℝ}
    (le : l ≤ r) (pos : 0 ≤ l.1 ∧ 0 ≤ l.2) (mid : x ∈ Set.Ioo (coord l v) (coord r v))
    (tip : h < coord r (!v)) (passed : passes f v x h)
    (early : s < event f v x) (late : event f v x < t) :
    stick v x h ⊆ interior (band (window l r f s) (window l r f t)) := by
  obtain ⟨mono, bounds, _⟩ := window_properties le f
  have start := (bounds s).1
  rintro _ ⟨y, hy, rfl⟩
  apply (open_band (mono (early.trans late).le)
    ⟨pos.1.trans start.1, pos.2.trans start.2⟩).mpr
  cases v
  · change s < f.symm x at early
    change f.symm x < t at late
    have before : f s < x := by
      simpa only [f.apply_symm_apply] using f.strictMono early
    have after : x < f t := by
      simpa only [f.apply_symm_apply] using f.strictMono late
    have passTime : h < f.symm x := f.lt_iff_lt.mp (by simpa only [f.apply_symm_apply] using (show f h < x from passed))
    exact ⟨hy.1, pos.2.trans_lt mid.1, hy.2.trans_lt (clip_beyond tip (passTime.trans late)),
      (clamp_cross mid).2.1.mpr after, Or.inr ((clamp_cross mid).1.mpr before)⟩
  · change s < x at early
    change x < t at late
    have passTime : h < f t := (show h < f x from passed).trans (f.strictMono late)
    exact ⟨pos.1.trans_lt mid.1, hy.1, (clamp_cross mid).2.1.mpr late,
      hy.2.trans_lt (clip_beyond tip passTime), Or.inl ((clamp_cross mid).1.mpr early)⟩

end Lax610153Proofs
