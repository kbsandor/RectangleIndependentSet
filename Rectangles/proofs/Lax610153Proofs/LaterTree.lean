import Lax610153Proofs.MovedSamples
import Lax610153Proofs.AxesComponent
import Lax610153Proofs.AxisTree
import Lax610153Proofs.TreeGraft

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.SegmentTrees Lax610153.Overlay
open Lax610153.Groups Lax610153.Levels Lax610153.Spines Lax610153.StripSchedule
open scoped Classical

variable {ι : Type} {s : ℕ}

private def laterAxes (L : List (Stage ι s)) : (ℝ ≃o ℝ) × (ℝ ≃o ℝ) :=
  match L with
  | [] => (OrderIso.refl _, OrderIso.refl _)
  | D :: L => (D.x.trans (laterAxes L).1, D.y.trans (laterAxes L).2)

/-- The cumulative point map applies the listed changes in stage order. -/
noncomputable def laterMap (L : List (Stage ι s)) : Point ≃ₜ Point :=
  axisMap (laterAxes L).1 (laterAxes L).2

theorem later_image (L : List (Stage ι s)) (P : Region) :
    laterImage L P = laterMap L '' P := by
  induction L generalizing P with
  | nil =>
    change P = id '' P
    exact (Set.image_id P).symm
  | cons D L ih =>
    change laterImage L (shift D '' P) = laterMap (D :: L) '' P
    rw [ih, Set.image_image]
    rfl

theorem later_injective (L : List (Stage ι s)) : Function.Injective (laterImage L) := by
  intro P Q eq
  rw [later_image, later_image] at eq
  exact Set.image_injective.mpr (laterMap L).injective eq

theorem later_tree (L : List (Stage ι s)) {w : ℕ} {P : Region} {V : Set Region}
    (t : RegionTree w P V) : RegionTree w (laterImage L P) (laterImage L '' V) := by
  rw [funext (later_image L)]
  exact axis_tree (laterAxes L).1 (laterAxes L).2 t

theorem later_mono (L : List (Stage ι s)) {P Q : Region} (sub : P ⊆ Q) :
    laterImage L P ⊆ laterImage L Q := by
  rw [later_image, later_image]
  exact Set.image_mono sub

theorem later_region (L : List (Stage ι s)) {P : Region} (p : IsRegion P) :
    IsRegion (laterImage L P) := by
  rw [later_image]
  exact (axis_region_iff (laterAxes L).1 (laterAxes L).2 P).mpr p

theorem later_sides (L : List (Stage ι s)) (P : Region) :
    sides (laterImage L P) = sides P := by
  rw [later_image]
  exact axis_sides (laterAxes L).1 (laterAxes L).2 P

theorem later_clip (L : List (Stage ι s)) (P Q : Region) :
    laterImage L (closure (interior (P ∩ Q))) =
      closure (interior (laterImage L P ∩ laterImage L Q)) := by
  simp only [later_image]
  exact axes_clip (laterAxes L).1 (laterAxes L).2 P Q

theorem later_interior (L : List (Stage ι s)) (P : Region) :
    interior (laterImage L P) = laterMap L '' interior P := by
  rw [later_image, (laterMap L).image_interior]

theorem later_apart (L : List (Stage ι s)) {P Q : Region}
    (dis : Disjoint (interior P) (interior Q)) :
    Disjoint (interior (laterImage L P)) (interior (laterImage L Q)) := by
  rw [later_interior, later_interior]
  exact Set.disjoint_image_of_injective (laterMap L).injective dis

theorem later_component_eq (L : List (Stage ι s)) (P : Region) (x : Point) :
    laterImage L (component P x) = component (laterImage L P) (laterMap L x) := by
  simp only [later_image]
  exact axes_component (laterAxes L).1 (laterAxes L).2 P x

theorem later_component (L : List (Stage ι s)) (P : Region) (x : Point) :
    ∃ y, laterImage L (component P x) = component (laterImage L P) y :=
  ⟨laterMap L x, later_component_eq L P x⟩

theorem later_frame {B : Cell} {S : ι → Segment} {m G : ℕ} {F : Finset Segment} {v : Fin m}
    {H : Memory} {visits : List (Level S B m s × Sheet m s)} {ds : List ℕ}
    {L : List (Stage ι s)} (parts : Partitions F v G H visits ds L) :
    laterImage L (boxSet B) = boxSet B := by
  induction parts with
  | last => rfl
  | @more H k l X Y d ds D tail rest here _ ih =>
    change laterImage rest (shift D '' boxSet B) = boxSet B
    rw [here.axes.2.2]
    exact ih

end Lax610153Proofs
