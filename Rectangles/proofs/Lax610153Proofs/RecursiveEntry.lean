import Lax610153Proofs.LaterTree
import Lax610153Proofs.TreeClip

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Spines Lax610153.Slabs Lax610153.Levels Lax610153.Overlay
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (base Record)
variable {ι : Type} {B : Cell} {S : ι → Segment} {m s d G : ℕ}
variable {k l : Level S B m s} {H : Memory} {D : Stage ι s}
variable {X Y : Sheet m s} {F : Finset Segment} {v : Fin m} {i j : Index s}
variable {P T : Region}

open Lax610153.Rim Lax610153.SegmentTrees Lax610153.Extensions
variable {rest : List (Stage ι s)} {tail : List (Level S B m s × Sheet m s)} {ds : List ℕ}
variable {V : Finset ι} {R : Region} {L w : ℕ}

/-- A depth-independent boundary complexity bound, also allowing the
initial frame. -/
def entrySides (m s G : ℕ) : ℕ :=
  let K := (base s)^m
  8 + (2*(32*K^2 + 128*((s+1)*K)^2 + G) + 4)

/-- The entry is computed after moving all strictly older slabs by
the coordinate change at the current visit. -/
def atEntry (H : Memory) (stages : List (Stage ι s)) (Z R : Region) (u : ℕ) :=
  IsRegion R ∧ R ⊆ Z ∧ sides R ≤ u ∧
    ∃ W ⊆ H.earlier.image (fun P => entryMap stages '' P), ∃ y,
      R = component (closure (interior (⋂ Q ∈ insert Z W, Q))) y

theorem moved_entry_bound (hs : 0 < s) (h : presents k.book X) (later : presents l.book Y)
    (here : AtScale F v G d H k l X Y D) (good : ∀ R ∈ H.earlier, IsRegion R)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) (hj : j ∈ members Y v)
    (W : Finset Region) (old : W ⊆ H.earlier.image (fun R => shift D '' R))
    (rest : List (Stage ι s)) (x : Point) :
    let f := entryMap rest
    let pieces := insert (zone l.A j) (insert (f '' T) (W.image (fun R => f '' R)))
    atEntry D.next rest (zone l.A j) (component (closure (interior (⋂ R ∈ pieces, R))) x)
      (entrySides m s G) := by
  intro f pieces
  let Z := zone l.A j
  let Q := f.symm '' Z
  have eq : f '' Q = Z := by simp [Q,Set.image_image]
  obtain ⟨regZ,costZ,_⟩ := whole_geometry hs later hj
  have regQ : IsRegion Q := (axis_region_iff (moveX rest).symm (moveY rest).symm Z).mpr regZ
  have countQ : sides Q ≤ 32*((base s)^m)^2 := by
    rw [show sides Q = sides Z from axis_sides (moveX rest).symm (moveY rest).symm Z]
    exact costZ.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (strip_intervals hs later hj).1 _))
  let U := component (closure (interior (⋂ R ∈ insert Q (insert T W), R))) (f.symm x)
  obtain ⟨ok,cost⟩ := entry_with_region h here good hi ht regQ countQ W old (f.symm x)
  have moved : f '' U = component (closure (interior (⋂ R ∈ pieces, R))) x := by
    have raw := axes_entry (moveX rest) (moveY rest) (insert T W) Q (f.symm x)
    change f '' U = component (closure (interior (⋂ R ∈ insert (f '' Q)
        ((insert T W).image (fun R => f '' R)), R))) (f (f.symm x)) at raw
    rw [eq,Finset.image_insert,f.apply_symm_apply] at raw
    exact raw
  have subset : component (closure (interior (⋂ R ∈ pieces, R))) x ⊆ Z :=
    (component_sub isClosed_closure _).trans (closure_minimal
      (interior_subset.trans (Set.iInter₂_subset (s := fun R _ => R)
        Z (show Z ∈ pieces from Finset.mem_insert_self _ _))) (region_isClosed regZ))
  refine ⟨?_,subset,?_,insert (f '' T) (W.image (fun R => f '' R)),?_,x,rfl⟩
  · rw [← moved]
    exact (axis_region_iff (moveX rest) (moveY rest) U).mpr ok
  · rw [← moved,show sides (f '' U) = sides U from axis_sides (moveX rest) (moveY rest) U]
    exact cost.trans (Nat.le_add_left _ _)
  rw [← Finset.image_insert]
  apply Finset.image_mono
  rw [here.memory]
  apply Finset.insert_subset
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
      (show i ∈ (D.strips : Set (Index s)) by rw [here.index]; exact hi),ht⟩)
  exact old.trans Finset.subset_union_left

/-- The entry representation is preserved by clipping at a current
slab and then at a next strip, with the next movement performed between
these two operations. No open components are joined. -/
theorem child_entry (hs : 0 < s) (h : presents k.book X) (later : presents l.book Y)
    (here : AtScale F v G d H k l X Y D) (good : ∀ R ∈ H.earlier, IsRegion R)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i)
    (cur : atEntry H (D::rest) (zone k.A i) R (entrySides m s G))
    (tile : P ∈ clipTiles (entryMap rest '' closure (interior (R ∩ T))) l.A Y v) :
    ∃ j ∈ members Y v, atEntry D.next rest (zone l.A j) P (entrySides m s G) := by
  let f := entryMap rest
  obtain ⟨_,_,_,W,old,y,rfl⟩ := cur
  obtain ⟨j,hj,x,hx,rfl⟩ := tile
  obtain ⟨M,_,_,div⟩ := here.chosen
  have sub : T ⊆ zone k.A i := by
    rw [← div.cover i hi]
    exact fun _ hp => Set.mem_iUnion₂.mpr ⟨T,ht,hp⟩
  let A := W.image (fun R => f '' R)
  have prior (S) (hs : S ∈ A) : IsRegion S := by
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp (old hQ)
    exact (axis_region_iff _ _ _).mpr ((axis_region_iff D.x D.y P).mpr (good _ hP))
  have regZ := (axis_region_iff (moveX rest) (moveY rest) _).mpr (whole_geometry hs h hi).1
  have regT := (axis_region_iff (moveX rest) (moveY rest) _).mpr (div.geometry i hi T ht).1
  have reduced := entry_restriction_indexed A regT (whole_geometry hs later hj).1 regZ
    prior (Set.image_mono sub) x (f y)
  have clip := axes_clip (moveX rest) (moveY rest)
    (component (closure (interior (⋂ Q ∈ insert (zone k.A i) W, Q))) y) T
  dsimp only at clip
  rw [axes_entry,Set.inter_comm _ (axisMap (moveX rest) (moveY rest) '' T)] at clip
  unfold entryMap at hx ⊢
  rw [clip] at hx ⊢
  erw [reduced hx]
  exact ⟨j,hj,moved_entry_bound hs h later here good hi ht hj W old rest x⟩

end Lax610153Proofs
