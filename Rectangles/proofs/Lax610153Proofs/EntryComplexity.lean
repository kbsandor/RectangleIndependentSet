import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.OverlayStep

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

theorem slab_sub_frame (h : presents k.book X) (here : AtScale F v G d H k l X Y D)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) : T ⊆ boxSet B := by
  obtain ⟨M,_,_,div⟩ := here.chosen
  have one : T ⊆ zone k.A i := by
    rw [← div.cover i hi]
    exact fun _ hp => Set.mem_iUnion₂.mpr ⟨T,ht,hp⟩
  rw [← (whole_partition h v).1]
  exact one.trans fun _ hp => Set.mem_iUnion₂.mpr ⟨i,hi,hp⟩

/-- TeX lines 900–918. Take any next strip, the preceding slab and
any selection of older slabs in their moved positions. The charge
is independent of the length of the earlier history. -/
theorem entry_with_region (h : presents k.book X)
    (here : AtScale F v G d H k l X Y D) (good : ∀ R ∈ H.earlier, IsRegion R)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) (regZ : IsRegion P)
    (countZ : sides P ≤ 32*((base s)^m)^2)
    (W : Finset Region) (old : W ⊆ H.earlier.image (fun R => shift D '' R)) (x : Point) :
    let K := (base s)^m
    let pieces := insert (P) (insert T W)
    let entry := component (closure (interior (⋂ R ∈ pieces, R))) x
    IsRegion entry ∧ sides entry ≤ 2*(32*K^2 + 128*((s+1)*K)^2 + G) + 4 := by
  intro K pieces entry
  obtain ⟨M,marks,_,div⟩ := here.chosen
  obtain ⟨regT,costT⟩ := div.geometry i hi T ht
  have cur : P ∈ pieces := Finset.mem_insert_self _ _
  have prev : T ∈ pieces := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have reg (R) (mem : R ∈ pieces) : IsRegion R := by
    rcases Finset.mem_insert.mp mem with rfl | mem
    · exact regZ
    rcases Finset.mem_insert.mp mem with rfl | mem
    · exact regT
    obtain ⟨Q,hP,rfl⟩ := Finset.mem_image.mp (old mem)
    exact (axis_region_iff D.x D.y Q).mpr (good _ hP)
  let A := M.filter (· ∈ interior T)
  have price : (A : Set Point).ncard ≤ G := by
    rw [Set.ncard_coe_finset]
    exact (div.limit i hi T ht).le
  have inherited (R : Region) (mem : R ∈ pieces) (ne : R ≠ P)
      (diff : R ≠ T) (p : Point) (inside : p ∈ interior T) (corner : reflexAt R p) :
      p ∈ (A : Set Point) := by
    have older := old ((Finset.mem_insert.mp ((Finset.mem_insert.mp mem).resolve_left ne)).resolve_left diff)
    apply Finset.mem_filter.mpr
    refine ⟨?_,inside⟩
    change p ∈ (M : Set Point)
    rw [marks]
    left
    have belongs : p ∈ interiorCorners B (H.earlier.image (fun P => shift D '' P)) :=
      ⟨interior_mono (slab_sub_frame h here hi ht) inside,
        Set.mem_iUnion₂.mpr ⟨R,older,(p,false),reflexAt_corner corner,rfl⟩⟩
    exact (prior_image H.earlier D.x D.y here.axes.2.2) ▸ belongs
  have region := clip_family pieces id reg ⟨_,cur⟩
  refine ⟨component_region region x,?_⟩
  have raw := component_intersection_bound pieces id reg cur prev A A.finite_toSet inherited x
  exact raw.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.add_le_add countZ costT) price)) 4)

/-- The unshifted next strip is a special case. -/
theorem entry_complexity (hs : 0 < s) (h : presents k.book X) (later : presents l.book Y)
    (here : AtScale F v G d H k l X Y D) (good : ∀ R ∈ H.earlier, IsRegion R)
    (hi : i ∈ members X v) (ht : T ∈ D.slabs i) (hj : j ∈ members Y v)
    (W : Finset Region) (old : W ⊆ H.earlier.image (fun R => shift D '' R)) (x : Point) :
    let K := (base s)^m
    let pieces := insert (zone l.A j) (insert T W)
    let entry := component (closure (interior (⋂ R ∈ pieces, R))) x
    IsRegion entry ∧ sides entry ≤ 2*(32*K^2 + 128*((s+1)*K)^2 + G) + 4 := by
  obtain ⟨regZ,costZ,_⟩ := whole_geometry hs later hj
  exact entry_with_region h here good hi ht regZ (costZ.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (strip_intervals hs later hj).1 _))) W old x

end Lax610153Proofs
