import Lax610153Proofs.EntryComplexity
import Lax610153Proofs.ClipTiles
import Lax610153Proofs.SlabPersistence
import Lax610153.Rim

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

open Lax610153.Rim
variable {rest : List (Stage ι s)} {tail : List (Level S B m s × Sheet m s)} {ds : List ℕ}

/-- Just the coordinate change at entry to the next visit. There is
no additional change at the terminal visit. -/
def moveX : List (Stage ι s) → (ℝ ≃o ℝ)
  | [] => OrderIso.refl _
  | D :: _ => D.x

def moveY : List (Stage ι s) → (ℝ ≃o ℝ)
  | [] => OrderIso.refl _
  | D :: _ => D.y

noncomputable def entryMap (L : List (Stage ι s)) := axisMap (moveX L) (moveY L)

theorem later_step (L : List (Stage ι s)) (P : Region) :
    laterImage L P = laterImage L.tail (entryMap L '' P) := by
  cases L with
  | cons => rfl
  | nil =>
    change P = id '' P
    rw [Set.image_id]

theorem moved_samples (showing : presents l.book Y)
    (marks : samples l.A Y v H.marks)
    (next : Partitions F v G H ((l,Y)::tail) ds rest) :
    samples l.A Y v (H.marks.image (entryMap rest)) := by
  let f := entryMap rest
  have stay (j) (hj : j ∈ members Y v) (x) (hx : x ∈ H.marks)
      (inStrip : x ∈ interior (zone l.A j)) :
      f x ∈ connectedComponentIn (interior (zone l.A j)) x := by
    cases next with
    | last => exact mem_connectedComponentIn inStrip
    | more here _ => exact here.stay j hj x hx inStrip
  have holds (p) (hp : p ∈ H.marks) (i) (hi : i ∈ members Y v) (x) :
      f p ∈ connectedComponentIn (interior (zone l.A i)) x ↔
      p ∈ connectedComponentIn (interior (zone l.A i)) x := by
    obtain ⟨j,hj,inJ⟩ := marks.1 p hp
    have fixed := stay j hj p hp inJ
    constructor
    · intro after
      have same : i = j := by
        by_contra diff
        exact Set.disjoint_left.mp ((whole_partition showing v).2 hi hj diff)
          (connectedComponentIn_subset _ _ after) (connectedComponentIn_subset _ _ fixed)
      subst j
      rw [connectedComponentIn_eq after,← connectedComponentIn_eq fixed]
      exact mem_connectedComponentIn inJ
    intro before
    rw [connectedComponentIn_eq before]
    exact stay i hi p hp (connectedComponentIn_subset _ _ before)
  constructor
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,inI⟩ := marks.1 p hp
    exact ⟨i,hi,connectedComponentIn_subset _ _ (stay i hi p hp inI)⟩
  intro i hi x hx
  obtain ⟨p,⟨hp,belongs⟩,unique⟩ := marks.2 i hi x hx
  refine ⟨f p,⟨Finset.mem_image_of_mem _ hp,(holds p hp i hi x).mpr belongs⟩,?_⟩
  rintro z ⟨hz,mem⟩
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  exact congrArg f (unique q ⟨hq,(holds q hq i hi x).mp mem⟩)

/-- The preceding slab has fewer than G component marks even after
the next axis change. Count precisely the unindexed tiles which miss
its clipping boundary in positive length. -/
theorem stage_rim_count (showing : presents l.book Y)
    (here : AtScale F v G d H k l X Y D)
    (next : Partitions F v G D.next ((l,Y)::tail) ds rest)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) (reg : IsRegion P)
    (sub : P ⊆ entryMap rest '' T) :
    (misses P (clipTiles P l.A Y v)).ncard < G := by
  obtain ⟨M,eq,_,div⟩ := here.chosen
  let f := entryMap rest
  have bound := div.limit i hi T ht
  obtain ⟨fin,cap⟩ := clip_samples_count reg showing (moved_samples showing here.sample next)
  have subset : ((D.next.marks.image f).filter (· ∈ interior P)) ⊆
      (M.filter (· ∈ interior T)).image f := by
    intro x hx
    obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    have old : p ∈ M := by
      change p ∈ (M : Set Point)
      rw [eq]
      exact Or.inr hp
    have inT : f p ∈ f '' interior T := by
      rw [f.image_interior]
      exact interior_mono sub inside
    obtain ⟨q,hq,same⟩ := inT
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨old,(f.injective same) ▸ hq⟩)
  unfold misses
  rw [← rim_free_tiles]
  exact lt_of_le_of_lt ((Set.ncard_image_le fin).trans (cap.trans
    ((Finset.card_le_card subset).trans Finset.card_image_le))) bound

end Lax610153Proofs
