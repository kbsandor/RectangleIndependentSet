import Lax610153.Children
import Lax610153Proofs.MotionSupport

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Sweeps
open Lax610153.Subdivision

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {C K : Set Cell} {w : Stroke} {x : ℝ}

/-- An arm assigned to a child is supported in the child's actual region. -/
theorem child_support (hc : C ∈ G.U) (hw : w ∈ (G.part C).arms)
    (bx : AtBase N.M w.tip.rod x) : supported w.tip x (area C) := by
  have ready := G.ready C hc
  have inSlot := ready.assigned hw
  have held := (slice_support (G.parent C hc) inSlot bx).2
  have base := arm_base_inside N.plan inSlot.1.1 inSlot.1.2.1 bx
  rw [(G.boxes C hc).2.2.2.2]
  exact fitted_support ready.valid ready.sub base held (ready.fits w hw x bx)

/-- If a retained arm meets a child interior, that child carries the arm. -/
theorem assigned_inside (hc : C ∈ G.U) (hk : K ∈ N.U)
    (hw : w ∈ carried N.M N.E K) (bx : AtBase N.M w.tip.rod x)
    (touch : (arm w.tip x ∩ interior (area C)).Nonempty) : w ∈ (G.part C).arms := by
  obtain ⟨Q, hQ, _, assigned⟩ := G.retain K hk w hw
  by_cases eq : C = Q
  · exact eq.symm ▸ assigned
  · obtain ⟨p, onArm, inC⟩ := touch
    have inQ := (child_support hQ assigned bx).1 onArm
    exact (Set.disjoint_left.mp (G.apart hc hQ eq) inC inQ).elim

private theorem area_frontier {C : Set Cell} (properBoxes : ∀ R ∈ C, proper R) :
    frontier (area C) ⊆ closure (interior (area C)) := by
  have regular : area C ⊆ closure (interior (area C)) := by
    intro p hp
    obtain ⟨R, hR, inR⟩ := Set.mem_iUnion₂.mp hp
    have size := properBoxes R hR
    have cover : boxSet R ⊆ area C := fun _ h => Set.mem_iUnion₂.mpr ⟨R, hR, h⟩
    have eq : closure (interior (boxSet R)) = boxSet R := by
      rw [boxSet, interior_prod_eq, closure_prod_eq, closure_interior_Icc size.1.ne,
        closure_interior_Icc size.2.ne]
    exact closure_mono (interior_mono cover) (eq.symm ▸ inR)
  exact frontier_subset_closure.trans (closure_minimal regular isClosed_closure)

/-- A retained arm lies entirely away from every child frontier. -/
theorem assigned_clear (hc : C ∈ G.U) (hk : K ∈ N.U)
    (hw : w ∈ carried N.M N.E K) (bx : AtBase N.M w.tip.rod x) :
    Disjoint (arm w.tip x) (frontier (area C)) := by
  obtain ⟨Q, hQ, _, assigned⟩ := G.retain K hk w hw
  have part := (child_support hQ assigned bx).1
  by_cases eq : Q = C
  · subst Q
    exact Set.disjoint_left.mpr (fun _ onArm boundary => boundary.2 (part onArm))
  · have disjoint := (G.apart hQ hc eq).closure_right isOpen_interior
    exact disjoint.mono part (area_frontier (G.boxes C hc).2.2.1)

end Lax610153Proofs
