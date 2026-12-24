import Lax610153Proofs.GroupState
import Lax610153Proofs.GroupRim
import Lax610153Proofs.GroupEdgeShift
import Lax610153Proofs.BagBalancePiece
import Lax610153Proofs.BagBalanceDivision
import Lax610153Proofs.SegBitGraft
import Lax610153Proofs.EntryPath

/-! A forward construction for §4. Move the previous tree before
clipping, then split its leaves by the new groups and by the slabs
of those groups. The global memory stores distinct reflex points.
Slab costs are paid once, independently of how many leaves meet them.
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees
open scoped Classical
variable {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
variable {G k d a : ℕ} {F : Finset Region}

theorem restrict_sweeps {U : Finset ι} (pack : Packed B S V k d F) (sub : U ⊆ V) :
    Packed B S U k d F := by
  refine ⟨?_,pack.connected,pack.cover,pack.apart,fun i hi => pack.located i (sub hi)⟩
  intro P hp
  obtain ⟨reg,price,W,geom,ord,hit,cost⟩ := pack.sweep P hp
  refine ⟨reg,price,W,geom,ord,hit,?_⟩
  intro R hr
  obtain ⟨E,n,h⟩ := cost R hr
  exact ⟨E,n,fun i hi => h i (sub hi)⟩

private theorem group_reflex_memory {W : Region → Finset Region} {u : ℕ}
    (old : Finset Point) (bound : old.card ≤ a)
    (count : (∑ P ∈ F, (W P).card) ≤ u+F.card)
    (slabs : ∀ P ∈ F, ∀ T ∈ W P, IsRegion T ∧ sides T ≤ 8*k^2) :
    ∃ M : Finset Point, M.card ≤ a+8*k^2*(F.card+u) ∧
      (∀ p ∈ M, p ∈ interior (boxSet B)) ∧
      ∀ P ∈ F, ∀ T ∈ W P, ∀ p ∈ interior (boxSet B),
        p ∈ old ∨ (p,false) ∈ corners T → p ∈ M := by
  let D := F.biUnion W
  have size : D.card ≤ u+F.card := Finset.card_biUnion_le.trans count
  have all (T : Region) (hT : T ∈ D) : IsRegion T ∧ sides T ≤ 8*k^2 := by
    obtain ⟨P,hp,mem⟩ := Finset.mem_biUnion.mp hT
    exact slabs P hp T mem
  have finite : (⋃ T ∈ D, Prod.fst '' corners T).Finite :=
    D.finite_toSet.biUnion fun T ht => (corners_finite (all T ht).1).image _
  let points := finite.toFinset
  have n : points.card ≤ 8*k^2*(F.card+u) := by
    rw [show points.card = _ from (Set.ncard_eq_toFinset_card _ finite).symm]
    calc
      _ ≤ ∑ T ∈ D, (Prod.fst '' corners T).ncard := D.set_ncard_biUnion_le _
      _ ≤ ∑ _T ∈ D, 8*k^2 := Finset.sum_le_sum fun T hT =>
        (Set.ncard_image_le (s := corners T) (f := Prod.fst) (corners_finite (all T hT).1)).trans
          (all T hT).2
      _ ≤ _ := by
        rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨(old ∪ points).filter (· ∈ interior (boxSet B)),
    (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add bound n)),
    fun _ hp => (Finset.mem_filter.mp hp).2,?_⟩
  intro P hp T ht p hfr h
  refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (h.imp_right fun hit => ?_),hfr⟩
  exact finite.mem_toFinset.mpr (Set.mem_iUnion₂.mpr
    ⟨T,Finset.mem_biUnion.mpr ⟨P,hp,ht⟩,(p,false),hit,rfl⟩)

/-- Advance the actual tree. At a terminal scale no batch is needed.
Here the next packing fixes exactly which groups receive samples. -/
theorem advance_groups {F' : Finset Region} {e : ℕ} (size : proper B)
    (hk : 1 ≤ k) (room : 8*k^2 ≤ G)
    (cur : CurrentGroups B S V G F a) (pack : Packed B S V k d F)
    (future : Packed B S V k e F') :
    ∃ u : ℕ, ∃ U ⊆ V, G*u ≤ a + F'.card ∧ V.card ≤ U.card + k*d*u ∧
      CurrentGroups B S U G F' (a+8*k^2*(F.card+u)) := by
  have pos : 1 ≤ G := (by have : 1 ≤ k^2 := Nat.pow_pos hk; omega)
  obtain ⟨Z,count,divide⟩ := group_batch pack hk pos
  obtain ⟨H,old,M,st,generic⟩ := group_shift size cur count
  obtain ⟨N,ncost,samples,newgen⟩ := group_samples future count
  have gen : ∀ x ∈ old ∪ N, x.1 ∉ Z ∧ x.2 ∉ Z :=
    fun x hx => (Finset.mem_union.mp hx).elim (generic x) (newgen x)
  obtain ⟨u,W,E,selected,loss,num,part⟩ := divide (old ∪ N) gen
  have rooms := selected.trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add st.small ncost))
  let U := V \ E
  have retained : V.card ≤ U.card + k*d*u := by
    have le : V.card ≤ U.card + E.card := by
      have sub : V ⊆ U ∪ E := fun i hi => Finset.mem_union.mpr
        ((em (i ∈ E)).symm.imp_left fun no => Finset.mem_sdiff.mpr ⟨hi,no⟩)
      exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    exact le.trans (Nat.add_le_add_left loss _)
  obtain ⟨O,nO,inO,rem⟩ := group_reflex_memory (B := B) (k := k) old st.small num
    (fun P h T ht => ⟨((part P h).2.1 T ht).1,((part P h).2.1 T ht).2.1⟩)
  let entry := fun R => IsRegion R ∧ sides R ≤ 10*G ∧ ∃ P ∈ H, ∃ Q ∈ F,
    R ⊆ Q ∧ ∀ x, reflexAt R x → reflexAt P x ∨ reflexAt Q x
  have divideRim (P : Region) (hP : P ∈ H) :
      ∃ A : Set Region, RegionTree (10^100*G^8) P A ∧
        (∀ i ∈ V, points (S i) ⊆ interior P → ∃ R ∈ A, points (S i) ⊆ interior R) ∧
        ∀ R ∈ A, entry R := by
    obtain ⟨reg,bound,few,limit,_⟩ := st.leaves P hP
    obtain ⟨A,tr,found,child⟩ := group_rim_of_proper pack size hk room reg
      (tree_leaf_subset st.tree hP) bound few st.mark limit
    exact ⟨A,tr,found,fun R hr => ⟨(child R hr).1,(child R hr).2.1,P,hP,(child R hr).2.2⟩⟩
  obtain ⟨A,tr,_,found,entries⟩ := refine_group_tree st.tree st.located divideRim
  let good := fun R => IsRegion R ∧ sides R ≤ 512*G^2 ∧
    {p | reflexAt R p}.ncard ≤ 2*G ∧ (N.filter (· ∈ interior R)).card ≤ G ∧
    (∀ p ∈ interior (boxSet B), reflexAt R p → p ∈ O)
  have below (R : Region) (hr : R ∈ A) :
      ∃ Y : Set Region, RegionTree (10^100*G^8) R Y ∧
        (∀ i ∈ U, points (S i) ⊆ interior R → ∃ D ∈ Y, points (S i) ⊆ interior D) ∧
        ∀ D ∈ Y, good D := by
    obtain ⟨regR,costR,P,hp,Q,hQ,sub,inh⟩ := entries R hr
    obtain ⟨cov,geom,slab,surv⟩ := part Q hQ
    have clip := clipped_tree slab regR
    rw [Set.inter_eq_self_of_subset_left sub,region_closure_interior regR] at clip
    refine ⟨_,widen_tree clip (clip_tree_price hk room costR),?_,?_⟩
    · intro i hi inside
      obtain ⟨T,ht,test⟩ := surv i (Finset.mem_sdiff.mp hi).1
        (Finset.mem_sdiff.mp hi).2 (inside.trans (interior_mono sub))
      refine ⟨_,⟨T,ht,rfl⟩,?_⟩
      rw [clip_interior regR (geom T ht).1]
      exact Set.subset_inter inside test
    rintro _ ⟨T,ht,rfl⟩
    obtain ⟨regT,boundT,small⟩ := geom T ht
    have subT : T ⊆ Q := by
      rw [← cov]
      exact Set.subset_iUnion₂_of_subset T ht Set.Subset.rfl
    have frame : T ⊆ boxSet B := by
      rw [← pack.cover]
      exact Set.subset_iUnion₂_of_subset Q hQ subT
    have few : (old.filter (· ∈ interior T)).card ≤ G := by
      refine le_trans (Finset.card_le_card ?_) small.le
      intro p h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_filter.mp h).1,
        (Finset.mem_filter.mp h).2⟩
    obtain ⟨valid,bd,n,orig⟩ := group_piece hk room (st.leaves P hp).1
      (pack.sweep Q hQ).shape regR regT frame subT boundT costR inh
      (st.leaves P hp).2.2.2.2 few
    refine ⟨valid,bd,n,?_,fun p h r => rem Q hQ T ht p h (orig p r)⟩
    have within : closure (interior (R ∩ T)) ⊆ T :=
      closure_minimal (interior_subset.trans Set.inter_subset_right) (region_isClosed regT)
    refine le_trans (Finset.card_le_card ?_) small.le
    intro p h
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mp h).1,
      interior_mono within (Finset.mem_filter.mp h).2⟩
  obtain ⟨Y,tree,fin,loc,valid⟩ := refine_group_tree tr (V := U)
    (fun i hi => found i (Finset.mem_sdiff.mp hi).1) below
  exact ⟨u,U,Finset.sdiff_subset,rooms,retained,Y,O,N,tree,fin,loc,samples,nO,inO,valid⟩

end Lax610153Proofs
