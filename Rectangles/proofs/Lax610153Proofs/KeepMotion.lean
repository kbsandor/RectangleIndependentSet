import Lax610153Proofs.JointMotion
import Lax610153Proofs.StripPartition
import Lax610153.Slabs
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Earlier marks and surviving segments under the joint motion
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.Schedules Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Versions (Record)

/-- Specialize the simultaneous motion to all segments strictly contained
in an earlier slab and to all marked points inside a present strip. -/
theorem keep_motion {B : Cell} {A : Source B} {m s : ℕ}
    {r : Record A m s} {X : Sheet m s} (h : presents r X) (v : Fin m)
    (E : Finset Point) (insideE : ∀ p ∈ E, p ∈ interior (boxSet B))
    {Z : Set ℝ} (count : Z.Countable)
    (F : Finset Segment) (H : Finset Region) (M : Finset Point) :
    ∃ f g : ℝ ≃o ℝ, piecewise f ∧ piecewise g ∧ axisMap f g '' boxSet B = boxSet B ∧
      (∀ p ∈ E, (axisMap f g p).1 ∉ Z ∧ (axisMap f g p).2 ∉ Z) ∧
      (∀ e ∈ F, ∀ P ∈ H, points e ⊆ interior P → points e ⊆ interior (axisMap f g '' P)) ∧
      (∀ i ∈ members X v, ∀ p ∈ M, p ∈ interior (zone A i) →
        axisMap f g p ∈ connectedComponentIn (interior (zone A i)) p) := by
  classical
  let contained := (F ×ˢ H).filter fun x => points x.1 ⊆ interior x.2
  let marked := ((members_finite h v).toFinset ×ˢ M).filter fun x => x.2 ∈ interior (zone A x.1)
  have compact (x : Segment × Region) (_ : x ∈ contained) : IsCompact (points x.1) := by
    unfold points
    split
    · exact isCompact_singleton.prod isCompact_Icc
    · exact isCompact_Icc.prod isCompact_singleton
  have inside (x : Segment × Region) (hx : x ∈ contained) : points x.1 ⊆ interior x.2 :=
    (Finset.mem_filter.mp hx).2
  let component (x : Index s × Point) := connectedComponentIn (interior (zone A x.1)) x.2
  have opened (x : Index s × Point) (_ : x ∈ marked) : IsOpen (component x) :=
    isOpen_interior.connectedComponentIn
  have inComponent (x : Index s × Point) (hx : x ∈ marked) : x.2 ∈ component x :=
    mem_connectedComponentIn (Finset.mem_filter.mp hx).2
  obtain ⟨f, g, pf, pg, frame, avoids, contains, stays⟩ :=
    joint_motion A.plan.size E insideE count contained (points ∘ Prod.fst) Prod.snd
      compact inside marked Prod.snd component opened inComponent
  refine ⟨f, g, pf, pg, frame, avoids, ?_, ?_⟩
  · intro e he P hP subset
    exact contains (e, P) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hP⟩, subset⟩)
  · intro i hi p hp interiorPoint
    exact stays (i, p) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(members_finite h v).mem_toFinset.mpr hi, hp⟩, interiorPoint⟩)

end Lax610153Proofs
