import Lax610153Proofs.StripLosses
import Lax610153Proofs.MarkEvents
import Lax610153Proofs.SlabSegments
import Lax610153Proofs.MarkAggregation
import Lax610153Proofs.CornerRecurrence
import Lax610153.Slabs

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

private theorem local_subset {i : Index s}
    (cover : (⋃ T ∈ L i, T) = zone A i) {T : Region} (mem : T ∈ L i) :
    interior T ⊆ interior (zone A i) := by
  apply interior_mono
  rw [← cover]
  exact Set.subset_iUnion₂ (s := fun T _ => T) T mem

/-- Simultaneous choice of actual cuts and slabs. A single partition
carries the mark test, all width certificates and the segment guarantee. -/
theorem slab_choice (hs : 0 < s) (h : presents r X) (v : Fin m)
    (M : Finset Point) (events : ∀ p ∈ M, eventAt A X v p) (hG : 0 < G) :
    ∃ (cuts : Index s → Finset ℝ) (L : Index s → Finset Region),
      G * cutCount (members_finite h v).toFinset cuts ≤ M.card ∧
      Division A X v G M cuts L ∧
      ∀ i ∈ members X v, ∃ tree : SlabPeeling ((cuts i).image (portion A i)) (zone A i) (L i),
        SlabPeeling.Bounded _ ((s+1)*(base s)^m) tree := by
  let _ : Nonempty (Index s) := ⟨Sum.inl ⟨∅,0,fun x _ => x⟩⟩
  have placements (p : Point) (hp : p ∈ M) :
      ∃ (i : Index s) (t : ℝ), i ∈ members X v ∧ p ∈ interior (zone A i) ∧
        p ∈ frontier (portion A i t) := by
    obtain ⟨i,hi,hp,t,ev⟩ := events p hp
    exact ⟨i,t,hi,hp,ev⟩
  choose! assign time pos using placements
  let W := (members_finite h v).toFinset
  have mem (i : Index s) : i ∈ W ↔ i ∈ members X v := (members_finite h v).mem_toFinset
  obtain ⟨cuts,price,chosen⟩ := mark_aggregation M W assign id time (portion A)
    (fun p hp => (mem _).mpr (pos p hp).1)
    (fun i hi => (whole_geometry hs h ((mem i).mp hi)).2.2.1)
    (fun i hi t => region_isClosed ((whole_geometry hs h ((mem i).mp hi)).2.2.2.1 t).1)
    (fun p hp => (pos p hp).2.2) hG
  choose! L spec using fun i hi => whole_slab_partition (v := v) hs h hi (cuts i)
  refine ⟨cuts,L,price,?_,?_⟩
  · refine ⟨fun i hi => (spec i hi).2.1, fun i hi => (spec i hi).2.2.1,
      fun i hi => (spec i hi).2.2.2.1, fun i hi => (spec i hi).2.2.2.2.2.1,?_,?_,?_⟩
    · intro i hi T hT
      obtain ⟨_,_,cover,_,strict,_⟩ := spec i hi
      apply (chosen i ((mem i).mpr hi)).2 _ (Finset.filter_subset _ _)
      · intro p hp
        obtain ⟨hm,inner⟩ := Finset.mem_filter.mp hp
        by_contra neq
        exact Set.disjoint_left.mp ((whole_partition h v).2 (pos p hm).1 hi neq)
          (pos p hm).2.1 (local_subset cover hT inner)
      intro t ht
      rcases strict T hT t ht with inside | outside
      · exact Or.inl fun _ hp => inside (Finset.mem_filter.mp hp).2
      · exact Or.inr fun _ hp => Set.disjoint_left.mp outside (Finset.mem_filter.mp hp).2
    · intro i hi t ht
      obtain ⟨p,hp,rfl,rfl⟩ := (chosen i ((mem i).mpr hi)).1 t ht
      exact ⟨p,hp,(pos p hp).2⟩
    intro i hi e safe
    obtain ⟨_,_,_,apart,_,_,pointSlab⟩ := spec i hi
    apply connected_tile (segment_connected e) (segment_nonempty e) apart
    intro p hp
    have all (t : ℝ) (ht : t ∈ cuts i) : p ∈ interior (portion A i t) ∨ p ∉ portion A i t := by
      rcases safe.2 t ht with inner | disjoint
      · exact Or.inl (inner hp)
      · exact Or.inr (Set.disjoint_left.mp disjoint hp)
    obtain ⟨T,inside,_⟩ := pointSlab p (safe.1 hp) all
    exact ⟨T,inside.1,inside.2⟩
  intro i hi
  have rowBound : rows i ≤ (s+1)*(base s)^m :=
    (strip_intervals hs h hi).1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hostIntervals : intervals (whole i) ((s+1)*(base s)^m) := by
    obtain ⟨W,fin,size,band,eq⟩ := whole_intervals h hi
    exact ⟨W,fin,size.trans rowBound,band,eq⟩
  refine ⟨(spec i hi).1, slab_peeling_width r (spec i hi).1
    ⟨whole i,whole_state h hi,hostIntervals,rfl⟩ ?_⟩
  intro R hR
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hR
  exact ⟨readAt i t,prefix_state h hi t,(strip_intervals hs h hi).2 t,rfl⟩

theorem unique_slab (h : presents r X) (D : Division A X v G M cuts L)
    (hi : i ∈ members X v) {e : Segment} (safe : followsCuts A cuts i e) :
    inOneSlab X v L e := by
  obtain ⟨T,loc,unique⟩ := D.located i hi e safe
  refine ⟨(i,T),⟨hi,loc⟩,?_⟩
  rintro ⟨j,U⟩ ⟨hj,mem,inside⟩
  have eq : j = i := by
    by_contra diff
    obtain ⟨p,hp⟩ := segment_nonempty e
    exact Set.disjoint_left.mp ((whole_partition h v).2 hj hi diff)
      (local_subset (D.cover j hj) mem (inside hp)) (safe.1 hp)
  subst j
  exact Prod.ext rfl (unique U ⟨mem,inside⟩)

/-- Each surviving segment has a unique containing open slab across
the whole frame. Several survivors may still need separation there. -/
theorem slab_losses (hs : 0 < s) (h : presents r X) (v : Fin m)
    (price : limits S V A d) (input : Free S V B) (D : Division A X v G M cuts L) :
    let b := Q r X + (s+1)*(base s)^m * cutCount (members_finite h v).toFinset cuts
    ∃ J F, Losses S V d r X v L b J F := by
  obtain ⟨J,F,num,sub,bound,assigned,free⟩ := strip_losses hs h v price input cuts
  refine ⟨J,F,num,sub,bound,?_,?_⟩
  · intro j hj rep
    obtain ⟨i,hi,safe⟩ := assigned j hj rep
    exact unique_slab h D hi safe
  intro a ha clean
  obtain ⟨i,hi,safe,row⟩ := free a ha clean
  exact ⟨unique_slab h D hi safe,i,hi,row⟩

end Lax610153Proofs
