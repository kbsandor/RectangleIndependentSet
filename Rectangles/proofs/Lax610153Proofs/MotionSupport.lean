import Lax610153.Subdivision
import Lax610153Proofs.MotionBoxes
import Lax610153Proofs.BoxSupport
import Lax610153Proofs.MotionParts
import Lax610153Proofs.PartEvents

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Groups Lax610153.Atlas Lax610153.Panels
open Lax610153.Arms Lax610153.Sweeps Lax610153.Schedules Lax610153.Slices
open Lax610153.Subdivision

/-- A fitted arm remains supported after restricting its panel to the motion. -/
theorem fitted_support {P : Region} {m : Motion} {w : Stroke} {x : ℝ} (h : m.valid)
    (sub : m.region ⊆ P) (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (held : supported w.tip x P) (fit : m.fits w x) : supported w.tip x m.region := by
  obtain ⟨R, _, boxSub, corridor⟩ := motion_corridor h ⟨w, x, fit, rfl⟩
  have inBox := box_support (boxSub.trans sub) hx held (corridor w x fit rfl)
  exact support_between boxSub sub inBox held (isClosed_Icc.prod isClosed_Icc)

/-- Each event strictly inside a slot retains its fitted arm and support. -/
theorem slice_support {B : Cell} {N : Layout B} {K : Set Cell} {s : Slot} {w : Stroke}
    {x : ℝ} (hk : K ∈ N.U) (hw : w ∈ holds N K s) (bx : AtBase N.M w.tip.rod x) :
    (slice N K s).fits w x ∧ supported w.tip x (slice N K s).region := by
  have atTime : (N.m K).time w ∈ Set.Ioo s.1 s.2 := hw.2
  obtain ⟨mem, tooth, y, by', held⟩ := hw.1
  have rod : w.tip.rod ∈ N.D \ N.M := ⟨in_plan N.plan mem, tooth⟩
  have eq := along_injective w.tip.rod.bar ((base_unique N.plan.diagram N.plan.spines rod).unique bx by')
  subst y
  have valid := N.valid K hk
  have fit := N.fits K hk w mem tooth x bx held
  have inside := arm_base_inside N.plan mem tooth bx
  have localFit := part_fits valid inside fit atTime
  obtain ⟨partValid, sub⟩ := part_valid valid (atTime.1.le.trans atTime.2.le)
  rw [N.region K hk] at sub
  exact ⟨localFit, fitted_support partValid sub inside held localFit⟩

end Lax610153Proofs
