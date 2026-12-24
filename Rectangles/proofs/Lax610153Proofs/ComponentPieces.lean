import Lax610153Proofs.TurnSum
import Lax610153Proofs.RegularClip

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

variable {P Q : Region} {p x : Point}

/-- An open component occupies the whole interior of each defining box
that it meets, even when the meeting point lies on a side of the box. -/
theorem component_box {R : Box ℝ} (box : proper R) (sub : boxSet R ⊆ P)
    (hp : p ∈ connectedComponentIn (interior P) x) (hit : p ∈ boxSet R) :
    interior (boxSet R) ⊆ connectedComponentIn (interior P) x := by
  have pc : IsPreconnected (interior (boxSet R)) := by
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  have inP := connectedComponentIn_subset _ _ hp
  have ext : IsPreconnected (insert p (interior (boxSet R))) :=
    pc.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset_iff.mpr ⟨(box_regular box).symm ▸ hit,subset_closure⟩)
  rw [connectedComponentIn_eq hp]
  exact (Set.subset_insert _ _).trans (ext.subset_connectedComponentIn (Set.mem_insert _ _)
    (Set.insert_subset_iff.mpr ⟨inP,interior_mono sub⟩))

theorem component_region (reg : IsRegion P) (x : Point) : IsRegion (component P x) := by
  obtain ⟨n,A,properA,eq⟩ := reg
  let U := connectedComponentIn (interior P) x
  let W := Finset.univ.filter (fun i => (U ∩ boxSet (A i)).Nonempty)
  have one (i) : boxSet (A i) ⊆ P := by rw [eq]; exact Set.subset_iUnion (fun j => boxSet (A j)) i
  have region := finite_boxes W A (fun i _ => properA i)
  have id : component P x = ⋃ i ∈ W, boxSet (A i) := by
    refine Set.Subset.antisymm (closure_minimal ?_ (region_isClosed region)) ?_
    · intro p hp
      have inP := interior_subset (connectedComponentIn_subset _ _ hp)
      rw [eq] at inP
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp inP
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,hp,hi⟩,hi⟩
    intro p hp
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨q,hq,hit⟩ := (Finset.mem_filter.mp hi).2
    rw [← box_regular (properA i)] at hp
    exact closure_mono (component_box (properA i) (one i) hq hit) hp
  exact id.symm ▸ region

theorem component_partition (reg : IsRegion P) :
    ∃ V : Finset Region, (∀ T, T ∈ V ↔ ∃ x ∈ interior P, component P x = T) ∧
      (⋃ T ∈ V, T) = P ∧ (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, IsRegion T ∧ (interior T).Nonempty ∧ IsPreconnected (interior T)) := by
  have closed := region_isClosed reg
  obtain ⟨n,A,size,eq⟩ := reg
  have reg' : IsRegion P := ⟨n,A,size,eq⟩
  choose sample inside using fun i => box_open_nonempty (size i)
  have sub (i) : boxSet (A i) ⊆ P := by rw [eq]; exact Set.subset_iUnion (fun j => boxSet (A j)) i
  let V := Finset.univ.image (fun i => component P (sample i))
  have mem (T) : T ∈ V ↔ ∃ x ∈ interior P, component P x = T := by
    constructor
    · intro hT
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
      exact ⟨_,interior_mono (sub i) (inside i),rfl⟩
    rintro ⟨x,hx,rfl⟩
    have inP := interior_subset hx
    rw [eq] at inP
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp inP
    have same := component_box (size i) (sub i) (mem_connectedComponentIn hx) hi (inside i)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg closure (connectedComponentIn_eq same).symm⟩
  have all (T) (ht : T ∈ V) : IsRegion T ∧ (interior T).Nonempty ∧ IsPreconnected (interior T) := by
    obtain ⟨x,hx,rfl⟩ := (mem T).mp ht
    rw [component_open_part closed]
    exact ⟨component_region reg' x,⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  refine ⟨V,mem,?_,?_,all⟩
  · have cl : IsClosed (⋃ T ∈ V, T) := isClosed_biUnion_finset fun T ht => region_isClosed (all T ht).1
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨T,ht,hp⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨x,_,rfl⟩ := (mem T).mp ht
      exact component_sub closed x hp
    conv => lhs; rw [← region_closure_interior reg']
    apply closure_minimal _ cl
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨_,(mem _).mpr ⟨x,hx,rfl⟩,subset_closure (mem_connectedComponentIn hx)⟩
  intro T ht R hr diff
  obtain ⟨x,_,rfl⟩ := (mem T).mp ht
  obtain ⟨y,_,rfl⟩ := (mem R).mp hr
  change Disjoint (interior (component P x)) (interior (component P y))
  rw [component_open_part closed,component_open_part closed]
  refine Set.disjoint_left.mpr fun z hzx hzy => diff ?_
  exact congrArg closure ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)

theorem component_turn_bound (reg : IsRegion P) (x : Point) :
    sides (component P x) ≤ 2 * {p | reflexAt (component P x) p}.ncard + 4 := by
  apply connected_turn_bound (component_region reg x)
  rw [component_open_part (region_isClosed reg)]
  exact isPreconnected_connectedComponentIn

theorem finite_reflex (reg : IsRegion P) : {p | reflexAt P p}.Finite :=
  ((corners_finite reg).image Prod.fst).subset fun p hp => ⟨(p,false),reflexAt_corner hp,rfl⟩

/-- The component bound at lines 907–918, with the geometric mark
condition exposed. All other input regions may overlap arbitrarily. -/
theorem component_intersection_bound {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) {current prior : ι}
    (hcur : current ∈ F) (hprev : prior ∈ F)
    (M : Set Point) (finite : M.Finite)
    (marked : ∀ i ∈ F, i ≠ current → i ≠ prior → ∀ p,
      p ∈ interior (R prior) → reflexAt (R i) p → p ∈ M) (x : Point) :
    sides (component (closure (interior (⋂ i ∈ F, R i))) x) ≤
      2 * (sides (R current) + sides (R prior) + M.ncard) + 4 := by
  have shape := clip_family F R reg ⟨current,hcur⟩
  have bd := reflex_intersection_count F R reg hcur hprev M finite marked
  have sub : {p | reflexAt (component (closure (interior (⋂ i ∈ F, R i))) x) p} ⊆
      {p | reflexAt (closure (interior (⋂ i ∈ F, R i))) p} :=
    fun _ hp => component_reflex isClosed_closure hp
  exact (component_turn_bound shape x).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 ((Set.ncard_le_ncard sub (finite_reflex shape)).trans bd)) 4)

end Lax610153Proofs
