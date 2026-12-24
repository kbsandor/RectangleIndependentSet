import Lax610153Proofs.ClipSamples

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.WholeStrips Lax610153.StripSchedule
open Lax610153.CellGrid (component)
open Lax610153.Versions (Record)
open scoped Classical

variable {B : Cell} {m s : ℕ} {A : Source B} {r : Record A m s} {X : Sheet m s}

/-- Take the closures of the open components in each regularized
intersection between the current region and a whole strip. -/
def clipTiles (P : Region) (A : Source B) (X : Sheet m s) (v : Fin m) : Set Region :=
  {T | ∃ i ∈ members X v, ∃ x ∈ interior P ∩ interior (zone A i),
    T = closure (connectedComponentIn (interior P ∩ interior (zone A i)) x)}

private theorem clipped_open {P Q : Region} (p : IsRegion P) (q : IsRegion Q) (x : Point) :
    interior (closure (connectedComponentIn (interior P ∩ interior Q) x)) =
      connectedComponentIn (interior P ∩ interior Q) x := by
  simpa only [component, clip_interior p q] using
    component_open_part (isClosed_closure : IsClosed (closure (interior (P ∩ Q)))) x

/-- The closed clipped pieces cover the current region, and their open
interiors are disjoint and connected. -/
theorem clip_tiles {P : Region} (p : IsRegion P) (sub : P ⊆ boxSet B)
    (h : presents r X) (v : Fin m) :
    (clipTiles P A X v).Finite ∧ (⋃ T ∈ clipTiles P A X v, T) = P ∧
      (clipTiles P A X v).PairwiseDisjoint interior ∧
      (∀ T ∈ clipTiles P A X v, IsRegion T ∧ IsConnected (interior T)) := by
  let U := clipTiles P A X v
  let W (i : Index s) := closure (interior (P ∩ zone A i))
  have region (i : Index s) (hi : i ∈ members X v) : IsRegion (zone A i) :=
    (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  have parts (i : Index s) (hi : i ∈ members X v) :
      ∃ V : Finset Region,
        (∀ T, T ∈ V ↔ ∃ x ∈ interior P ∩ interior (zone A i),
          T = closure (connectedComponentIn (interior P ∩ interior (zone A i)) x)) ∧
        (⋃ T ∈ V, T) = W i := by
    obtain ⟨V, mem, cover, _, _⟩ := component_partition (clip_region p (region i hi))
    refine ⟨V, ?_, cover⟩
    simpa only [component, clip_interior p (region i hi), eq_comm] using mem
  choose! V mem cover using parts
  have uEq : U = ⋃ i ∈ members X v, (V i : Set Region) := by
    ext T
    constructor
    · rintro ⟨i,hi,x,hx,eq⟩
      exact Set.mem_iUnion₂.mpr ⟨i,hi,(mem i hi T).mpr ⟨x,hx,eq⟩⟩
    · intro ht
      obtain ⟨i,hi,ht⟩ := Set.mem_iUnion₂.mp ht
      obtain ⟨x,hx,eq⟩ := (mem i hi T).mp ht
      exact ⟨i,hi,x,hx,eq⟩
  have fin : U.Finite := by
    rw [uEq]
    exact (members_finite h v).biUnion (fun i _ => (V i).finite_toSet)
  have all (T : Region) (ht : T ∈ U) : IsRegion T ∧ IsConnected (interior T) := by
    obtain ⟨i,hi,x,hx,rfl⟩ := ht
    have reg := component_region (clip_region p (region i hi)) x
    refine ⟨?_, ?_⟩
    · simpa only [component, clip_interior p (region i hi)] using reg
    · rw [clipped_open p (region i hi)]
      exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  have partition := whole_partition h v
  refine ⟨fin, ?_, ?_, all⟩
  · apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨T,ht,hz⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨i,hi,x,hx,rfl⟩ := ht
      exact closure_minimal (fun y hy => interior_subset (connectedComponentIn_subset _ _ hy).1)
        (region_isClosed p) hz
    have closed : IsClosed (⋃ T ∈ U, T) := fin.isClosed_biUnion
      fun T ht => region_isClosed (all T ht).1
    conv => lhs; rw [← region_closure_interior p]
    apply closure_minimal _ closed
    intro z hz
    have inB := sub (interior_subset hz)
    rw [← partition.1] at inB
    obtain ⟨i,hi,hz'⟩ := Set.mem_iUnion₂.mp inB
    have inClip : z ∈ W i := by
      rw [← region_closure_interior (region i hi)] at hz'
      rw [show W i = closure (interior (P ∩ zone A i)) from rfl, interior_inter]
      exact isOpen_interior.inter_closure ⟨hz,hz'⟩
    rw [← cover i hi] at inClip
    obtain ⟨T,ht,inside⟩ := Set.mem_iUnion₂.mp inClip
    exact Set.mem_iUnion₂.mpr ⟨T, by rw [uEq]; exact Set.mem_iUnion₂.mpr ⟨i,hi,ht⟩, inside⟩
  intro T ht R hr ne
  obtain ⟨i,hi,x,hx,rfl⟩ := ht
  obtain ⟨j,hj,y,hy,rfl⟩ := hr
  change Disjoint (interior (closure (connectedComponentIn (interior P ∩ interior (zone A i)) x)))
    (interior (closure (connectedComponentIn (interior P ∩ interior (zone A j)) y)))
  rw [clipped_open p (region i hi), clipped_open p (region j hj)]
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have same : i = j := by
    by_contra diff
    exact Set.disjoint_left.mp (partition.2 hi hj diff)
      (connectedComponentIn_subset _ _ hz).2 (connectedComponentIn_subset _ _ hz').2
  subst j
  exact ne (congrArg closure ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm))

/-- The projection of the indexed pieces counted by samples consists
exactly of the clipped tiles with no segment on the clipping frontier. -/
theorem rim_free_tiles (P : Region) (A : Source B) (X : Sheet m s) (v : Fin m) :
    Prod.snd '' rimFreeClips P A X v =
      {T ∈ clipTiles P A X v | ∀ e : Segment, ¬ points e ⊆ frontier P ∩ T} := by
  ext T
  constructor
  · rintro ⟨⟨i,R⟩,⟨hi,⟨x,hx,eq⟩,none⟩,rfl⟩
    exact ⟨⟨i,hi,x,hx,eq.symm⟩,none⟩
  · rintro ⟨⟨i,hi,x,hx,eq⟩,none⟩
    exact ⟨(i,T),⟨hi,⟨x,hx,eq.symm⟩,none⟩,rfl⟩

end Lax610153Proofs
