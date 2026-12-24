import Lax610153Proofs.AxisRegions
import Lax610153Proofs.EntryRestriction
import Mathlib.Topology.Homeomorph.Lemmas

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical

/-- Increasing changes of the two axes carry the closure of an open
component to the corresponding component in the moved region. -/
theorem axes_component (g h : ℝ ≃o ℝ) (R : Region) (x : Point) :
    let f := axisMap g h
    f '' component R x = component (f '' R) (f x) := by
  dsimp only
  rw [component, component, axis_image_closure]
  by_cases inside : x ∈ interior R
  · rw [(axisMap g h).image_connectedComponentIn inside, axis_image_interior]
  · have outside : axisMap g h x ∉ interior (axisMap g h '' R) := by
      rw [← axis_image_interior]
      rintro ⟨y, hy, eq⟩
      exact inside ((axisMap g h).injective eq ▸ hy)
    rw [connectedComponentIn_eq_empty inside, connectedComponentIn_eq_empty outside, Set.image_empty]

/-- Moving a finite family and taking its intersection commute. -/
theorem axes_intersection (g h : ℝ ≃o ℝ) (X : Finset Region) :
    let f := axisMap g h
    f '' (⋂ T ∈ X, T) = ⋂ T ∈ X.image (fun R => f '' R), T := by
  dsimp only
  induction X using Finset.induction_on with
  | empty =>
    simp [(axisMap g h).surjective.range_eq]
  | @insert T X fresh ih =>
    rw [Finset.set_biInter_insert, Set.image_inter (axisMap g h).injective, ih,
      Finset.image_insert, Finset.set_biInter_insert]

/-- The moved entry is reconstructed from the moved strip and the moved
earlier regions. -/
theorem axes_entry (g h : ℝ ≃o ℝ) (X : Finset Region) (Z : Region) (x : Point) :
    let f := axisMap g h
    f '' component (closure (interior (⋂ T ∈ insert Z X, T))) x =
      component (closure (interior (⋂ T ∈ insert (f '' Z) (X.image (fun R => f '' R)), T))) (f x) := by
  dsimp only
  rw [axes_component, axis_image_closure, axis_image_interior, axes_intersection, Finset.image_insert]

/-- Regularized clipping commutes with an increasing axis change. -/
theorem axes_clip (g h : ℝ ≃o ℝ) (R Z : Region) :
    let f := axisMap g h
    f '' closure (interior (R ∩ Z)) = closure (interior ((f '' R) ∩ (f '' Z))) := by
  dsimp only
  rw [axis_image_closure, axis_image_interior, Set.image_inter (axisMap g h).injective]

end Lax610153Proofs
