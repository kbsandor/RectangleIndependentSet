import Lax610153Proofs.ChildPorts
import Lax610153Proofs.Climb
import Lax610153Proofs.ChildTwins

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Extensions Lax610153.Groups
open Lax610153.Arms Lax610153.Panels Lax610153.Sweeps Lax610153.Schedules
open Lax610153.Copies Lax610153.Subdivision Lax610153.Predecessor

variable {B : Cell} {A : Source B} {N : Layout B}
variable {G : Lax610153.Children.Family A N} {C : Set Cell}

/-- The assigned arms of a child are exactly the arms geometrically
supported in that child. -/
theorem carried_eq (hc : C ∈ G.U) : carried N.M N.E C = (G.part C).arms := by
  have parent := G.parent C hc
  have clear := N.til.clear (G.host C) parent
  have contained := child_subset hc
  ext w
  constructor
  · rintro ⟨mem, tooth, x, bx, held⟩
    have heldHost := support_up N.plan clear contained mem tooth bx held
    have inHost : w ∈ carried N.M N.E (G.host C) := ⟨mem, tooth, x, bx, heldHost⟩
    have tip := tip_in_arm w.tip (arm_base_inside N.plan mem tooth bx)
    exact assigned_inside hc parent inHost bx ⟨_, tip, held.1 tip⟩
  · intro assigned
    obtain ⟨mem, tooth, x, bx, _⟩ := ((G.ready C hc).assigned assigned).1
    exact ⟨mem, tooth, x, bx, child_support hc assigned bx⟩

/-- The child motions give schedules for the actual supported arms. -/
theorem refined_timed (G : Lax610153.Children.Family A N) :
    Timed N.M N.E G.U G.ports (fun C => (G.part C).m.time) G.clockAt
      (fun C => (G.part C).m.cutAt) := by
  constructor
  · intro C hc
    have ready := G.ready C hc
    have arms := carried_eq hc
    have region := (G.boxes C hc).2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i _
      exact motion_port ready.valid i
    · rw [arms]
      exact ready.distinct
    · intro t
      rw [region]
      exact (motion_cuts ready.valid t).2
    · intro w hw tooth x bx held t
      have assigned : w ∈ (G.part C).arms := arms ▸ ⟨hw, tooth, x, bx, held⟩
      exact fit_cut ready.valid (ready.fits w assigned x bx) t
    · intro w hw i hi label
      exact child_reads hc (arms ▸ hw) hi.1 label
  · intro C hc t
    exact (motion_cuts (G.ready C hc).valid t).1

end Lax610153Proofs
