import Lax610153.Slices
import Lax610153Proofs.OpenBand
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions Lax610153.Arms
open Lax610153.Shapes Lax610153.Patterns Lax610153.Sweeps Lax610153.Schedules
open Lax610153.Pieces Lax610153.Slices

private theorem flat_arm_coordinate {v : Bool} {w : Stroke} {x : ℝ} {p : Point}
    (dir : sideOf w = !v) (member : p ∈ arm w.tip x) :
    coord p (!v) = w.tip.rod.bar.level := by
  obtain ⟨s, _, rfl⟩ := member
  rw [← dir]
  cases hv : w.tip.rod.bar.vertical <;> simp [along, coord, sideOf, hv]

theorem fit_cut {m : Motion} {w : Stroke} {x : ℝ} (h : m.valid) (fit : m.fits w x) (t : ℝ) :
    arm w.tip x ∩ m.cutAt t = if t = m.time w then arm w.tip x else ∅ := by
  cases m with
  | flat v l r b top =>
    obtain ⟨dir, _, inside⟩ := fit
    change arm w.tip x ∩ crossCut v l r b top t =
      if t = w.tip.rod.bar.level then arm w.tip x else ∅
    by_cases atTime : t = w.tip.rod.bar.level
    · rw [if_pos atTime]
      apply Set.inter_eq_left.mpr
      intro p hp
      have within := inside hp
      rw [interior_slab] at within
      have level := (flat_arm_coordinate dir hp).trans atTime.symm
      exact ⟨within.1, level, level ▸ within.2⟩
    · rw [if_neg atTime]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact atTime (hp.2.2.1.symm.trans (flat_arm_coordinate dir hp.1))
  | bent o a l r f =>
    obtain ⟨_, _, mid, _, tip, projected, passed⟩ := fit
    have inside : stick (sideOf w) (baseCoord o a w) (tipHeight o a w) ⊆ interior (band l r) := by
      rintro p ⟨u, hu, rfl⟩
      apply (open_band h.1 ⟨h.2.1.le, h.2.2.1.le⟩).mpr
      cases hv : sideOf w <;> rw [hv] at mid tip
      · exact ⟨hu.1, h.2.2.1.trans mid.1, hu.2.trans_lt tip, mid.2, Or.inr mid.1⟩
      · exact ⟨h.2.1.trans mid.1, hu.1, mid.2, hu.2.trans_lt tip, Or.inl mid.1⟩
    have hit := stick_cut f mid tip inside passed t
    change arm w.tip x ∩ moving o a l r f t =
      if t = event f (sideOf w) (baseCoord o a w) then arm w.tip x else ∅
    apply Set.image_injective.mpr (chart_inj o a)
    unfold moving
    rw [Set.image_inter_preimage, projected, ← hit]
    split <;> simp [projected]

theorem motion_cuts {m : Motion} (h : m.valid) (t : ℝ) :
    small (m.cutAt t) ∧ m.cutAt t ⊆ interior m.region := by
  cases m with
  | flat v l r b top =>
    change small (crossCut v l r b top t) ∧
      crossCut v l r b top t ⊆ interior (if b < top then slab v l r b top else ∅)
    refine ⟨cross_small v h.1 t, ?_⟩
    intro p hp
    have nonempty : b < top := hp.2.2.1.trans hp.2.2.2
    rw [if_pos nonempty, interior_slab]
    exact ⟨hp.1, hp.2.1.symm ▸ hp.2.2⟩
  | bent o a l r f =>
    refine ⟨moving_small ⟨h.2.1.le, h.2.2.1.le⟩ h.1 o a f t, ?_⟩
    intro p hp
    exact (chart_interior (fun _ => Iff.rfl) p).mpr hp.1

theorem motion_port {m : Motion} (h : m.valid) (i : Rod) : Clock (m.readPort i) := by
  cases m with
  | flat => exact id_clock
  | bent o a l r f => exact clock_law o a f h.2.2.2 i

end Lax610153Proofs
