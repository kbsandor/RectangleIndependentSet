import Lax610153.Overlay
import Lax610153Proofs.KeepMotion
import Lax610153Proofs.SlabLevel
import Lax610153Proofs.SlabTree
import Lax610153Proofs.NextMarks
import Lax610153Proofs.Grid

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripFamily Lax610153.CyclicStrip
open Lax610153.Strips Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.BandRegions Lax610153.StripPrefixes Lax610153.PrefixOrder
open Lax610153.Versions (Record base)
open Lax610153.WholeStrips
open scoped Classical
variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s} {f g : Tick → Prop}

open Lax610153.Spines Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.Panels Lax610153.SweepCharges Lax610153.Levels Lax610153.Combs
variable {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ} {cuts : Index s → Finset ℝ}
open Lax610153.Slabs
variable {M : Finset Point} {G : ℕ} {L : Index s → Finset Region}
open Lax610153.Overlay Lax610153.SegmentTrees Lax610153.Schedules
variable {k l : Level S B m s} {Y : Sheet m s} {H : Memory}

theorem prior_finite (B : Cell) (H : Memory) (good : ∀ P ∈ H.earlier, IsRegion P) :
    (interiorCorners B H.earlier).Finite := by
  exact (H.earlier.finite_toSet.biUnion fun P hp =>
    (corners_finite (good P hp)).image Prod.fst).subset Set.inter_subset_right

/-- Moving every earlier slab moves exactly its interior corner points,
including coincident turn incidences. -/
theorem prior_image (H : Finset Region) (f g : ℝ ≃o ℝ)
    (frame : axisMap f g '' boxSet B = boxSet B) :
    interiorCorners B (H.image (fun P => axisMap f g '' P)) =
      axisMap f g '' interiorCorners B H := by
  have eq : axisMap f g '' interior (boxSet B) = interior (boxSet B) := by
    rw [axis_image_interior,frame]
  unfold interiorCorners
  rw [Set.image_inter (axisMap f g).injective,eq]
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨Q,hQ,z,hz,rfl⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    rw [axis_corners] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨t.1,Set.mem_iUnion₂.mpr ⟨P,hP,t,ht,rfl⟩,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨P,hP,t,ht,rfl⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hP,(axisMap f g t.1,t.2),?_,rfl⟩
    rw [axis_corners]
    exact ⟨t,ht,rfl⟩

theorem stage_regions {F : Finset Segment} {D : Stage ι s}
    (here : AtScale F v G d H k l X Y D) (good : ∀ P ∈ H.earlier, IsRegion P) :
    ∀ P ∈ D.next.earlier, IsRegion P := by
  intro P hp
  rw [here.memory] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hp
    exact (axis_region_iff D.x D.y T).mpr (good T hT)
  · obtain ⟨i,hi,m⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨_,_,_,div⟩ := here.chosen
    exact (div.geometry i (here.index ▸ (show i ∈ (D.strips : Set (Index s)) from hi)) P m).1

/-- Construct the next partition from the actual earlier slabs. The two
numerical inequalities use the same selected prefixes as the dissection. -/
theorem overlay_step (hs : 0 < s) (hG : 0 < G) (h : presents k.book X)
    (later : presents l.book Y) (price : limits S k.q.free k.A d)
    (v : Fin m) (F : Finset Segment) (H : Memory) (good : ∀ P ∈ H.earlier, IsRegion P) :
    ∃ D, AtScale F v G d H k l X Y D := by
  let E := (prior_finite B H good).toFinset
  have old : (E : Set Point) = interiorCorners B H.earlier := Set.Finite.coe_toFinset _
  obtain ⟨Z,count,read⟩ := mark_events hs h v
  obtain ⟨M,size,gen,sample⟩ := next_marks hs later v count
  have inside (p : Point) (hp : p ∈ E) : p ∈ interior (boxSet B) :=
    ((prior_finite B H good).mem_toFinset.mp hp).1
  obtain ⟨f,g,pf,pg,frame,generic,keep,stay⟩ := keep_motion h v E inside count F H.earlier H.marks
  let φ := axisMap f g
  let marks := E.image φ ∪ M
  have events (p : Point) (hp : p ∈ marks) : eventAt k.A X v p := by
    rcases Finset.mem_union.mp hp with past | future
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp past
      have interiorFrame : φ q ∈ interior (boxSet B) := by
        have mem := Set.mem_image_of_mem (axisMap f g) (inside q hq)
        rw [axis_image_interior,frame] at mem
        exact mem
      exact read _ interiorFrame (generic q hq).1 (generic q hq).2
    · exact read p (gen p future).1 (gen p future).2.1 (gen p future).2.2
  obtain ⟨cuts,L,charge,div,trees⟩ := slab_choice hs h v marks events hG
  obtain ⟨J,R,loss⟩ := slab_losses hs h v price k.recorded.valid.input div
  let W := (members_finite h v).toFinset
  let moved := H.earlier.image (fun P => φ '' P)
  let allSlabs := moved ∪ W.biUnion L
  let D : Stage ι s := ⟨f,g,W,cuts,L,⟨allSlabs,M⟩,J,R⟩
  refine ⟨D,Set.Finite.coe_toFinset _,⟨pf,pg,frame⟩,keep,stay,sample,rfl,
    ⟨marks,?_,events,div⟩,?_,loss,?_,?_⟩
  · change ((E.image φ ∪ M : Finset Point) : Set Point) = (φ '' interiorCorners B H.earlier) ∪ M
    rw [Finset.coe_union,Finset.coe_image,old]
  · intro i hi
    obtain ⟨tree,width⟩ := trees i hi
    exact slab_tree width
  · have bound := (Finset.card_union_le (E.image φ) M).trans
      (Nat.add_le_add Finset.card_image_le size)
    rw [show E.card = (interiorCorners B H.earlier).ncard from
      (Set.ncard_eq_toFinset_card _ (prior_finite B H good)).symm] at bound
    exact charge.trans bound
  have cost := new_corners_count hs h v cuts L div.number div.geometry
  have sub : interiorCorners B allSlabs ⊆ φ '' interiorCorners B H.earlier ∪ newCorners X v L := by
    intro p hp
    obtain ⟨P,hP,y⟩ := Set.mem_iUnion₂.mp hp.2
    rcases Finset.mem_union.mp hP with mo | now
    · left
      rw [show φ '' interiorCorners B H.earlier = interiorCorners B moved from
        (prior_image H.earlier f g frame).symm]
      exact ⟨hp.1,Set.mem_iUnion₂.mpr ⟨P,mo,y⟩⟩
    · obtain ⟨i,hi,hP⟩ := Finset.mem_biUnion.mp now
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,(members_finite h v).mem_toFinset.mp hi,
        Set.mem_iUnion₂.mpr ⟨P,hP,y⟩⟩)
  exact (Set.ncard_le_ncard sub (((prior_finite B H good).image φ).union cost.1)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le (prior_finite B H good)) cost.2))

end Lax610153Proofs
