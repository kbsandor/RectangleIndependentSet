import Lax610153Proofs.BagPeeling
import Lax610153Proofs.RimGraph

/-!
# Boundary and contact charges for groups of strip tiles
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.PlanarBags Lax610153.Spines Lax610153.Extensions

private theorem subtype_tile_union {V : Finset Region} (A : Finset ↥V) :
    tileUnion (A.image Subtype.val) = ⋃ a ∈ A, a.val := by
  classical
  ext p
  simp only [tileUnion, Set.mem_iUnion₂, Finset.mem_image]
  constructor
  · rintro ⟨T, ⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ha, hp⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨a.val, ⟨a, ha, rfl⟩, hp⟩

/-- Every internal point on a group boundary lies on a removed tile's frontier.
A point contact is treated by constructing a positive cross-group contact in
an open neighborhood that misses the removed frontiers. -/
theorem group_frontier {V : Finset Region} {B : Box ℝ}
    (reg : ∀ T ∈ V, IsRegion T) (cover : (⋃ T ∈ V, T) = boxSet B)
    (apart : (V : Set Region).PairwiseDisjoint interior) (R A : Finset ↥V)
    (cross : ∀ ⦃a b⦄, a ∈ A → b ∉ A → (tileGraph V).Adj a b → a ∈ R ∨ b ∈ R) :
    frontier (⋃ a ∈ A, a.val) ∩ interior (boxSet B) ⊆ ⋃ a ∈ R, frontier a.val := by
  classical
  let D := ⋃ a ∈ A, a.val
  let C := V.attach \ A
  let E := ⋃ b ∈ C, b.val
  let U := interior (boxSet B) \ ⋃ a ∈ R, frontier a.val
  have regD : IsRegion D := by
    rw [show D = _ from (subtype_tile_union A).symm]
    exact tileUnion_region _ (by
      intro T hT
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hT
      exact reg _ a.property)
  have closedD := region_isClosed regD
  have closedE : IsClosed E := isClosed_biUnion_finset fun b _ => region_isClosed (reg _ b.property)
  have openU : IsOpen U := isOpen_interior.sdiff
    (isClosed_biUnion_finset fun _ _ => isClosed_frontier)
  have frame : boxSet B ⊆ D ∪ E := by
    intro p hp
    rw [← cover] at hp
    obtain ⟨T, hT, hp⟩ := Set.mem_iUnion₂.mp hp
    let a : ↥V := ⟨T, hT⟩
    by_cases hA : a ∈ A
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, hA, hp⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_sdiff.mpr
        ⟨Finset.mem_attach _ _, hA⟩, hp⟩)
  intro p hp
  by_contra no
  obtain ⟨s, seg⟩ := region_frontier_segment regD openU hp.1 ⟨hp.2, no⟩
  have left : points s ⊆ D := fun _ hz => closedD.closure_eq ▸ (seg hz).1.1
  have right : points s ⊆ E := by
    intro z hz
    by_contra out
    have sub : interior (boxSet B) \ E ⊆ D :=
      fun _ hq => (frame (interior_subset hq.1)).resolve_right hq.2
    exact (seg hz).1.2
      (interior_maximal sub (isOpen_interior.sdiff closedE) ⟨(seg hz).2.1, out⟩)
  have left' : points s ⊆ ⋃ T ∈ A.image Subtype.val, T := by
    change points s ⊆ tileUnion (A.image Subtype.val)
    rwa [subtype_tile_union]
  obtain ⟨T, hT, t, ht⟩ := cover_subsegment (A.image Subtype.val)
    (by
      intro T hT
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hT
      exact region_isClosed (reg _ a.property)) left'
  have right' : points t ⊆ ⋃ Q ∈ C.image Subtype.val, Q := by
    rw [show (⋃ Q ∈ C.image Subtype.val, Q) = E from subtype_tile_union C]
    exact fun _ hz => right (ht hz).1
  obtain ⟨Q, hQ, w, hw⟩ := cover_subsegment (C.image Subtype.val)
    (by
      intro Q hQ
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hQ
      exact region_isClosed (reg _ b.property)) right'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hQ
  have notIn : b ∉ A := (Finset.mem_sdiff.mp hb).2
  have ne : a ≠ b := fun eq => notIn (eq ▸ ha)
  have adj : (tileGraph V).Adj a b := ⟨ne, w, fun _ hz => ⟨(ht (hw hz).1).2, (hw hz).2⟩⟩
  let z := along w w.lo
  have onW : z ∈ points w := along_mem.mpr ⟨le_rfl, w.length_pos.le⟩
  have nearZ : z ∈ U := (seg (ht (hw onW).1).1).2
  have atA : z ∈ a.val := (ht (hw onW).1).2
  have atB : z ∈ b.val := (hw onW).2
  have disj := apart a.property b.property (fun eq => ne (Subtype.ext eq))
  have rimA : z ∈ frontier a.val := ⟨subset_closure atA, fun inside =>
    Set.disjoint_left.mp (disj.symm.closure_left isOpen_interior)
      ((region_closure_interior (reg _ b.property)).symm ▸ atB) inside⟩
  have rimB : z ∈ frontier b.val := ⟨subset_closure atB, fun inside =>
    Set.disjoint_left.mp (disj.closure_left isOpen_interior)
      ((region_closure_interior (reg _ a.property)).symm ▸ atA) inside⟩
  rcases cross ha notIn adj with removed | removed
  · exact nearZ.2 (Set.mem_iUnion₂.mpr ⟨a, removed, rimA⟩)
  · exact nearZ.2 (Set.mem_iUnion₂.mpr ⟨b, removed, rimB⟩)

/-- One set of free-segment losses covers every group whose crossing edges are
incident to the removed tiles. Charging each removed tile once suffices,
regardless of how many groups share a side with it. -/
theorem group_boundary_loss {V : Finset Region} {B : Box ℝ}
    (reg : ∀ T ∈ V, IsRegion T) (cover : (⋃ T ∈ V, T) = boxSet B)
    (apart : (V : Set Region).PairwiseDisjoint interior) (R : Finset ↥V)
    {ι : Type} {S : ι → Segment} {F : Finset ι} {n : ℕ}
    (free : Free S F B)
    (tileLoss : ∀ a ∈ R, ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ n ∧
      ∀ i ∈ F, (points (S i) ∩ frontier a.val).Nonempty → i ∈ J) :
    ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ R.card * n ∧
      ∀ A : Finset ↥V,
        (∀ ⦃a b⦄, a ∈ A → b ∉ A → (tileGraph V).Adj a b → a ∈ R ∨ b ∈ R) →
        ∀ i ∈ F, (points (S i) ∩ frontier (⋃ a ∈ A, a.val)).Nonempty → i ∈ J := by
  classical
  let hits (a : ↥V) := F.filter (fun i => (points (S i) ∩ frontier a.val).Nonempty)
  have count (a : ↥V) (ha : a ∈ R) : (hits a).card ≤ n := by
    obtain ⟨J, _, cnt, all⟩ := tileLoss a ha
    apply (Finset.card_le_card (s := hits a) (t := J) ?_).trans cnt
    intro i hi
    exact all i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  let J := R.biUnion hits
  have sub : J ⊆ F := by
    intro i hi
    obtain ⟨a, _, h⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp h).1
  have cost : J.card ≤ R.card * n := by
    calc
      _ ≤ ∑ a ∈ R, (hits a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ R, n := Finset.sum_le_sum count
      _ = R.card * n := by simp
  refine ⟨J, sub, cost, ?_⟩
  rintro A cross i hi ⟨p, atSeg, atGroup⟩
  have inFrame : p ∈ interior (boxSet B) := by
    simpa only [boxSet, openBox, interior_prod_eq, interior_Icc] using free.inside i hi atSeg
  obtain ⟨a, ha, atA⟩ := Set.mem_iUnion₂.mp
    (group_frontier reg cover apart R A cross ⟨atGroup, inFrame⟩)
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hi, p, atSeg, atA⟩⟩

end Lax610153Proofs
