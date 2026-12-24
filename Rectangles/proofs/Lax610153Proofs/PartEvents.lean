import Lax610153.Slices
import Lax610153Proofs.OpenBand
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions Lax610153.Regions
open Lax610153.Arms Lax610153.Shapes Lax610153.Patterns Lax610153.Sweeps
open Lax610153.Schedules Lax610153.Slices

private theorem arm_level {w : Stroke} {x : ℝ} {p : Point} (hp : p ∈ arm w.tip x) :
    coord p (sideOf w) = w.tip.rod.bar.level := by
  obtain ⟨y, _, rfl⟩ := hp
  cases hv : w.tip.rod.bar.vertical <;> simp [along, coord, sideOf, hv]

private theorem sliced_base {l r : Point} {f : ℝ ≃o ℝ} {v : Bool} {x s t : ℝ}
    (mid : x ∈ Set.Ioo (coord l v) (coord r v))
    (early : s < event f v x) (late : event f v x < t) :
    x ∈ Set.Ioo (coord (window l r f s) v) (coord (window l r f t) v) := by
  cases v
  · change s < f.symm x at early
    change f.symm x < t at late
    have before : f s < x := by
      simpa only [f.apply_symm_apply] using f.strictMono early
    have after : x < f t := by
      simpa only [f.apply_symm_apply] using f.strictMono late
    exact ⟨(clamp_cross mid).1.mpr before, (clamp_cross mid).2.1.mpr after⟩
  · exact ⟨(clamp_cross mid).1.mpr early, (clamp_cross mid).2.1.mpr late⟩

/-- A fitting arm survives in a slice whenever its event is strictly inside
the slice's time interval. -/
theorem part_fits {m : Motion} {w : Stroke} {x s t : ℝ} (h : m.valid)
    (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi) (fit : m.fits w x)
    (eventTime : m.time w ∈ Set.Ioo s t) : (m.part s t).fits w x := by
  cases m with
  | flat v l r b d =>
    obtain ⟨dir, _, held⟩ := fit
    have inside := held (tip_in_arm w.tip hx)
    rw [interior_slab] at inside
    have mid := inside.2
    rw [← dir, arm_level (tip_in_arm w.tip hx)] at mid
    have before : clip b d s < w.tip.rod.bar.level := (clamp_cross mid).1.mpr eventTime.1
    have after : w.tip.rod.bar.level < clip b d t := (clamp_cross mid).2.1.mpr eventTime.2
    refine ⟨dir, before.trans after, ?_⟩
    intro p hp
    have old := held hp
    rw [interior_slab] at old
    change p ∈ interior (slab v l r (clip b d s) (clip b d t))
    rw [interior_slab]
    refine ⟨old.1, ?_⟩
    rw [← dir, arm_level hp]
    exact ⟨before, after⟩
  | bent o a l r f =>
    obtain ⟨lr, posX, posY, _⟩ := h
    obtain ⟨base, signEq, mid, pos, tip, eq, passed⟩ := fit
    have mid' := sliced_base (f := f) mid eventTime.1 eventTime.2
    have held := stick_slice (f := f) lr ⟨posX.le, posY.le⟩ mid tip passed eventTime.1 eventTime.2
    have tipInside := held (Set.mem_image_of_mem (pair (sideOf w) (baseCoord o a w))
      (show tipHeight o a w ∈ Set.Ioc 0 (tipHeight o a w) from ⟨pos, le_rfl⟩))
    obtain ⟨_, _, tipX, tipY⟩ := band_inside tipInside
    have tip' : tipHeight o a w < coord (window l r f t) (!sideOf w) := by
      cases hv : sideOf w
      · simpa [pair, hv, coord] using tipX
      · simpa [pair, hv, coord] using tipY
    exact ⟨base, signEq, mid', pos, tip', eq, passed⟩

private theorem wider_bounds (lo hi a b : ℝ) :
    ∃ s t : ℝ, s < a ∧ b < t ∧ s < t ∧ s ≤ lo ∧ hi ≤ t := by
  let s := min a lo - 1
  let t := max (max a b) hi + 1
  refine ⟨s, t, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [s]
    linarith [min_le_left a lo]
  · dsimp [t]
    linarith [(le_max_right a b).trans (le_max_left (max a b) hi)]
  · dsimp [s, t]
    linarith [min_le_left a lo, (le_max_left a b).trans (le_max_left (max a b) hi)]
  · dsimp [s]
    linarith [min_le_right a lo]
  · dsimp [t]
    linarith [le_max_right (max a b) hi]

/-- The clamps reach their original endpoints on a sufficiently wide slice. -/
theorem part_extremes {m : Motion} (h : m.valid) (a b : ℝ) :
    ∃ s t : ℝ, s < a ∧ b < t ∧ s < t ∧ m.part s t = m := by
  cases m with
  | flat v l r lo hi =>
    obtain ⟨_, ordered⟩ := h
    obtain ⟨s, t, sa, bt, st, left, right⟩ := wider_bounds lo hi a b
    have first : clip lo hi s = lo := max_eq_left ((min_le_left _ _).trans left)
    have last : clip lo hi t = hi := by
      simp only [clip, min_eq_right right, max_eq_right ordered]
    refine ⟨s, t, sa, bt, st, ?_⟩
    change Motion.flat v l r (clip lo hi s) (clip lo hi t) = Motion.flat v l r lo hi
    rw [first, last]
  | bent o d l r f =>
    obtain ⟨lr, _, _, _⟩ := h
    obtain ⟨mono, bounds, lo, hi, _, wl, wr⟩ := window_properties lr f
    obtain ⟨s, t, sa, bt, st, left, right⟩ := wider_bounds lo hi a b
    have first : window l r f s = l := le_antisymm
      (by simpa only [wl] using mono left) (bounds s).1
    have last : window l r f t = r := le_antisymm (bounds t).2
      (by simpa only [wr] using mono right)
    refine ⟨s, t, sa, bt, st, ?_⟩
    change Motion.bent o d (window l r f s) (window l r f t) f = Motion.bent o d l r f
    rw [first, last]

end Lax610153Proofs
