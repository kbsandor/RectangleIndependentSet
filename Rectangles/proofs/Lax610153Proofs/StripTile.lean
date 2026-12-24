import Lax610153Proofs.StripPartition
import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.StripLosses

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Groups Lax610153.Strips Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.BandRegions Lax610153.TimeRanges Lax610153.Spines Lax610153.Combs
open Lax610153.SweepCharges Lax610153.Panels Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions (Record base)
open scoped Classical

private theorem component_count {P : Region} {F : Set Cell} (fin : F.Finite)
    (properF : ∀ C ∈ F, proper C) (eq : P = area F) (V : Finset Region)
    (found : ∀ T ∈ V, ∃ x ∈ interior P, component P x = T) :
    V.card ≤ F.ncard := by
  choose sample inside using fun i : ↥F => box_open_nonempty (properF i.1 i.2)
  let W := fin.toFinset.attach.image (fun i => component P (sample ⟨i.1, fin.mem_toFinset.mp i.2⟩))
  have sub : V ⊆ W := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := found T ht
    have insideF := interior_subset hx
    rw [eq] at insideF
    obtain ⟨C,hC,meet⟩ := Set.mem_iUnion₂.mp insideF
    have subC : boxSet C ⊆ P := by
      rw [eq]
      exact fun _ hp => Set.mem_iUnion₂.mpr ⟨C,hC,hp⟩
    have here := component_box (properF C hC) subC (mem_connectedComponentIn hx) meet
      (inside ⟨C,hC⟩)
    exact Finset.mem_image.mpr ⟨⟨C,fin.mem_toFinset.mpr hC⟩,Finset.mem_attach _ _,
      congrArg closure (connectedComponentIn_eq here).symm⟩
  apply (Finset.card_le_card sub).trans
  calc
    W.card ≤ fin.toFinset.attach.card := Finset.card_image_le
    _ = F.ncard := by rw [Finset.card_attach, Set.ncard_eq_toFinset_card _ fin]

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s} {x : Point}

/-- The regularized components of a strip are counted by its proper sweep boxes. -/
theorem strip_tile_partition (h : presents r X) (hi : i ∈ members X v) :
    ∃ V : Finset Region, (∀ T, T ∈ V ↔ ∃ x ∈ interior (zone A i), component (zone A i) x = T) ∧
      (⋃ T ∈ V, T) = zone A i ∧ (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) ∧ V.card ≤ 2 * rows i := by
  have geom : IsRegion (zone A i) :=
    (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  obtain ⟨V,mem,cover,disj,each⟩ := component_partition geom
  obtain ⟨F,fin,count,properF,eq⟩ := sweep_boxes r (whole_state h hi) (whole_intervals h hi)
  exact ⟨V,mem,cover,disj,fun T ht => ⟨(each T ht).1,(each T ht).2⟩,
    (component_count fin properF eq V (fun T ht => (mem T).mp ht)).trans count⟩

/-- The actual tiles of a fixed version, omitting the empty pieces.
Every proper sweep box contributes to just one component, giving a
linear tile bound in the row count. -/
theorem strip_tiles (hs : 0 < s) (h : presents r X) (v : Fin m) :
    ∃ V : Finset Region, (∀ T, T ∈ V ↔
      ∃ i ∈ members X v, ∃ x ∈ interior (zone A i), component (zone A i) x = T) ∧
      (⋃ T ∈ V, T) = boxSet B ∧ (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) ∧ V.card ≤ 2 * Q r X := by
  let W := (members_finite h v).toFinset
  have spec (i : Index s) :
      ∃ V : Finset Region, i ∈ members X v →
        (∀ T, T ∈ V ↔ ∃ x ∈ interior (zone A i), component (zone A i) x = T) ∧
        (⋃ T ∈ V, T) = zone A i ∧ (V : Set Region).PairwiseDisjoint interior ∧
        (∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) ∧ V.card ≤ 2 * rows i := by
    by_cases hi : i ∈ members X v
    · obtain ⟨V,data⟩ := strip_tile_partition h hi
      exact ⟨V,fun _ => data⟩
    · exact ⟨∅,fun hx => (hi hx).elim⟩
  choose U prop using spec
  have hW (i : Index s) : i ∈ W ↔ i ∈ members X v := (members_finite h v).mem_toFinset
  let V := W.biUnion U
  have mv (T : Region) : T ∈ V ↔ ∃ i ∈ members X v, T ∈ U i :=
    ⟨fun ht => by
      obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp ht
      exact ⟨i,(hW i).mp hi,hit⟩,
     fun ⟨i,hi,hit⟩ => Finset.mem_biUnion.mpr ⟨i,(hW i).mpr hi,hit⟩⟩
  have cover := (whole_partition h v).1
  have apart := (whole_partition h v).2
  refine ⟨V,fun T => ?_,?_,?_,?_,?_⟩
  · refine (mv T).trans ⟨?_,?_⟩
    · rintro ⟨i,hi,hit⟩
      exact ⟨i,hi,((prop i hi).1 _).mp hit⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨i,hi,((prop i hi).1 _).mpr hx⟩
  · rw [← cover]
    ext p
    constructor
    · rintro hp
      obtain ⟨T,ht,hit⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i,hi,inU⟩ := (mv T).mp ht
      exact Set.mem_iUnion₂.mpr ⟨i,hi,(prop i hi).2.1 ▸ Set.mem_iUnion₂.mpr ⟨T,inU,hit⟩⟩
    · rintro hp
      obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp hp
      rw [← (prop i hi).2.1] at hit
      obtain ⟨T,ht,hp⟩ := Set.mem_iUnion₂.mp hit
      exact Set.mem_iUnion₂.mpr ⟨T,(mv T).mpr ⟨i,hi,ht⟩,hp⟩
  · intro T ht Z hz diff
    obtain ⟨i,hi,tileT⟩ := (mv T).mp ht
    obtain ⟨j,hj,tileZ⟩ := (mv Z).mp hz
    by_cases same : i = j
    · subst j
      exact (prop i hi).2.2.1 tileT tileZ diff
    · have sub (k : Index s) (hk : k ∈ members X v) (R : Region) (hR : R ∈ U k) :
          R ⊆ zone A k := fun p hp => (prop k hk).2.1 ▸ Set.mem_iUnion₂.mpr ⟨R,hR,hp⟩
      exact Disjoint.mono (interior_mono (sub i hi T tileT)) (interior_mono (sub j hj Z tileZ))
        (apart hi hj same)
  · intro T ht
    obtain ⟨i,hi,hit⟩ := (mv T).mp ht
    exact (prop i hi).2.2.2.1 T hit
  · calc
      V.card ≤ ∑ i ∈ W, (U i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ W, 2 * rows i := Finset.sum_le_sum fun i hi => (prop i ((hW i).mp hi)).2.2.2.2
      _ = 2 * ∑ i ∈ W, rows i := by rw [Finset.mul_sum]
      _ ≤ 2 * Q r X := Nat.mul_le_mul_left 2 (rows_le_Q hs h v)

private theorem tile_frontier_closed {P : Region} (h : IsClosed P) :
    frontier P = P \ interior P := by
  rw [frontier, h.closure_eq]

private theorem component_frontier_in {P : Region} (closed : IsClosed P) :
    frontier (component P x) ⊆ frontier P := by
  rw [tile_frontier_closed (show IsClosed (component P x) from isClosed_closure),
    tile_frontier_closed closed]
  rintro p ⟨hp, outside⟩
  refine ⟨component_sub closed x hp, fun h => outside ?_⟩
  rw [component_open_part closed]
  exact component_mem h hp

/-- A tile boundary is on a swept side of one of the originating strip rows. -/
theorem strip_tile_frontier (h : presents r X) (hi : i ∈ members X v) :
    frontier (component (zone A i) x) ⊆ ⋃ j < rows i, frontier (span A (atRow i j)) := by
  let W := atRow i '' (Finset.range (rows i) : Set ℕ)
  have fin : W.Finite := (Finset.finite_toSet _).image _
  have band : ∀ I ∈ W, Band I := by
    rintro _ ⟨j,hj,rfl⟩
    exact ((row_data h hi).2 j (Finset.mem_range.mp hj)).1
  have reading (a : Tick) : whole i a ↔ ∃ I ∈ W, ∃ y ∈ I, y.1 = a.1 := by
    constructor
    · rintro ⟨j,hj,y,hy,e⟩
      exact ⟨_,⟨j,Finset.mem_range.mpr hj,rfl⟩,y,hy,e⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,y,hy,e⟩
      exact ⟨j,Finset.mem_range.mp hj,y,hy,e⟩
  have cl : IsClosed (zone A i) := region_isClosed (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  obtain ⟨_, eq⟩ := sweep_eq r (whole_state h hi) fin band reading
  have rowCover : zone A i = ⋃ I ∈ W, span A I := eq
  intro p hp
  have fr := component_frontier_in cl hp
  change p ∈ frontier (zone A i) at fr
  rw [tile_frontier_closed cl] at fr
  have hit := fr.1
  rw [rowCover] at hit
  obtain ⟨_,⟨j,hj,rfl⟩,past⟩ := Set.mem_iUnion₂.mp hit
  refine Set.mem_iUnion₂.mpr ⟨j,Finset.mem_range.mp hj,subset_closure past,fun inside => fr.2 ?_⟩
  apply interior_mono _ inside
  rw [rowCover]
  exact fun _ here => Set.mem_iUnion₂.mpr ⟨_,⟨j,hj,rfl⟩,here⟩

/-- Component turns cost at most a quadratic function of the number of
rows, including when components have point contacts. -/
theorem strip_tile_sides (h : presents r X) (hi : i ∈ members X v) :
    sides (component (zone A i) x) ≤ 64 * (rows i)^2 + 4 := by
  obtain ⟨reg, price⟩ := sweep_complexity r (whole_state h hi) (whole_intervals h hi)
  have compare : {p | reflexAt (component (zone A i) x) p}.ncard ≤ sides (zone A i) :=
    Set.ncard_le_ncard_of_injOn (fun p => (p,false))
      (fun _ hp => reflexAt_corner (component_reflex (region_isClosed reg) hp))
      (fun _ _ _ _ eq => congrArg Prod.fst eq) (corners_finite reg)
  calc
    sides (component (zone A i) x) ≤ 2 * {p | reflexAt (component (zone A i) x) p}.ncard + 4 :=
      component_turn_bound reg x
    _ ≤ 2 * (32 * (rows i)^2) + 4 := Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (compare.trans price)) _
    _ = 64 * (rows i)^2 + 4 := by ring

/-- The free segments meeting a tile boundary are charged to its whole
strip, at most once per segment even when a contact is a corner. -/
theorem strip_tile_free {ι : Type} {S : ι → Segment} {F : Finset ι} {d : ℕ}
    (h : presents r X) (hi : i ∈ members X v) (price : limits S F A d) :
    ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ 168 * (d+2) * rows i ∧
      ∀ a ∈ F, (points (S a) ∩ frontier (component (zone A i) x)).Nonempty → a ∈ J := by
  obtain ⟨J,count,safe⟩ := free_sides r price (whole_state h hi) (whole_intervals h hi)
  have closed := region_isClosed (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  refine ⟨J ∩ F,Finset.inter_subset_right,(Finset.card_le_card Finset.inter_subset_left).trans count,?_⟩
  rintro a ha ⟨p,hp,hit⟩
  apply Finset.mem_inter.mpr
  refine ⟨?_,ha⟩
  by_contra out
  have bdy := component_frontier_in closed hit
  rw [tile_frontier_closed closed] at bdy
  rcases safe a out ha with inside | apart
  · exact bdy.2 (inside hp)
  · exact Set.disjoint_left.mp apart hp bdy.1

open Lax610153.Required Lax610153.StripPrefixes Lax610153.PrefixOrder
open Lax610153.Sweeps Lax610153.Extensions

private def strip_represents (r : Record A m s) (i : Index s) (j : Rod) :=
  ∃ k ∈ A.M, ∃ C ∈ A.U, ∃ D ∈ A.U,
    ∃ w ∈ carried A.M A.E C, ∃ u ∈ carried A.M A.E D,
      w.tip = ⟨j,true⟩ ∧ u.tip = ⟨j,false⟩ ∧
      togetherAt (readAt i) (eventCopy A r.R C k w) (eventCopy A r.R D k u)

/-- Every represented segment outside a set of at most two endpoint
charges per row lies strictly inside a single tile. -/
theorem strip_tile_assigned (hs : 0 < s) (h : presents r X) (v : Fin m) :
    ∃ J : Finset Rod, J.card ≤ 2 * Q r X ∧
      ∀ j ∉ J, protectedAt r X v j →
        ∃ i ∈ members X v, ∃ x ∈ interior (zone A i),
          points j.bar ⊆ interior (component (zone A i) x) := by
  let W := (members_finite h v).toFinset
  have each (i : Index s) (hi : i ∈ W) :
      ∃ J : Finset Rod, J.card ≤ 2 * rows i ∧ ∀ j ∉ J,
        strip_represents r i j → points j.bar ⊆ interior (zone A i) := by
    have member := (members_finite h v).mem_toFinset.mp hi
    obtain ⟨J, count, safe⟩ := assigned_sides r (whole_state h member) (whole_intervals h member)
    refine ⟨J,count,?_⟩
    rintro j out ⟨k,hk,C,hC,D,hD,w,hw,u,hu,tw,tu,⟨t, entered⟩,sync⟩
    have left := (whole_read h member _).mpr ⟨t,entered⟩
    have right := (whole_read h member _).mpr ⟨t,(sync t).mp entered⟩
    exact (safe j out k hk C hC D hD w hw u hu tw tu (iff_of_true left right)).1 left
  obtain ⟨J, count, safe⟩ := collect_charges W (fun i => 2 * rows i)
    (fun i j => strip_represents r i j → points j.bar ⊆ interior (zone A i)) each
  refine ⟨J,count.trans ?_,?_⟩
  · rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (rows_le_Q hs h v)
  intro j out hrep
  obtain ⟨k,hk,_,C,hC,D,hD,w,hw,u,hu,tw,tu,sync⟩ := assigned_event h v hrep
  have together : ∃ i ∈ members X v, strip_represents r i j := by
    rcases sync with ⟨p,hp,read⟩ | ⟨c,hc,read⟩
    · exact ⟨.inl p,Or.inl ⟨p,hp,rfl⟩,k,hk,C,hC,D,hD,w,hw,u,hu,tw,tu,read⟩
    · exact ⟨.inr c,Or.inr ⟨c,hc,rfl⟩,k,hk,C,hC,D,hD,w,hw,u,hu,tw,tu,read⟩
  obtain ⟨i,hi,rep⟩ := together
  have inside := safe j out i ((members_finite h v).mem_toFinset.mpr hi) rep
  obtain ⟨x,hx⟩ := segment_nonempty j.bar
  have closed : IsClosed (zone A i) := region_isClosed (sweep_complexity r (whole_state h hi) (whole_intervals h hi)).1
  refine ⟨i,hi,x,inside hx,?_⟩
  rw [component_open_part closed]
  exact (segment_connected j.bar).subset_connectedComponentIn hx inside

end Lax610153Proofs
