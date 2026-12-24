import Lax610153.BandRegions
import Lax610153Proofs.PartEvents
import Lax610153Proofs.MotionBoxes
import Lax610153Proofs.MotionParts

namespace Lax610153Proofs
open Lax610153.Arms Lax610153.BandRegions Lax610153.Definitions Lax610153.Extensions
open Lax610153.Groups Lax610153.Predecessor Lax610153.Slices Lax610153.TimeRanges
open Lax610153.Patterns Lax610153.Sweeps

/-- A fitted arm lies in the interior of the region swept by an open
neighborhood of its event. Either copy suffices at each covered time. -/
theorem swept_arm {B : Cell} (A : Source B) (f : Tick → Prop) {C : Set Cell}
    (hc : C ∈ A.U) {w : Stroke} {x l r : ℝ}
    (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (fit : (A.m C).fits w x) (enter : (A.m C).time w ∈ Set.Ioo l r)
    (covered : ∀ t ∈ Set.Ioo l r, ∃ d, f ((C,t),d)) :
    arm w.tip x ⊆ interior (sweep A f) := by
  have ordered : l ≤ r := (enter.1.trans enter.2).le
  have sliceValid := (part_valid (A.valid C hc) ordered).1
  have sliceFit := part_fits (A.valid C hc) hx fit enter
  obtain ⟨Q, _, inside, holds⟩ :=
    motion_corridor (v := sideOf w) sliceValid ⟨w, x, sliceFit, rfl⟩
  have sliceInSweep : ((A.m C).part l r).region ⊆ sweep A f :=
    fun _ hp => ⟨C, hc, l, r, ordered, covered, hp⟩
  exact (holds w x sliceFit rfl).trans (interior_mono (inside.trans sliceInSweep))

end Lax610153Proofs
