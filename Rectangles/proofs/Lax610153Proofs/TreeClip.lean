import Lax610153.SegmentTrees
import Lax610153Proofs.CornerSupport
import Lax610153Proofs.ChildBound

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.SegmentTrees
open scoped Classical

private theorem tree_root_region {W : ℕ} {P : Region} {V : Set Region}
    (t : RegionTree W P V) : IsRegion P := by
  cases t
  · assumption
  · assumption

private theorem tree_empty_leaves {W : ℕ} {P : Region} {V : Set Region}
    (t : RegionTree W P V) (empty : P = ∅) : V = {∅} := by
  induction t with
  | leaf P reg budget => rw [empty]
  | split P C V reg ne cover apart budget below ih =>
    have childEmpty (Q : Region) (hQ : Q ∈ C) : Q = ∅ := by
      apply Set.subset_empty_iff.mp
      intro x hx
      have inside : x ∈ ⋃ Q ∈ C, Q := Set.mem_iUnion₂.mpr ⟨Q,hQ,hx⟩
      rwa [cover, empty] at inside
    ext Q
    constructor
    · intro hQ
      obtain ⟨L, hL, mem⟩ := Set.mem_iUnion₂.mp hQ
      rwa [ih L hL (childEmpty L hL)] at mem
    · intro hQ
      obtain ⟨L,hL⟩ := ne
      exact Set.mem_iUnion₂.mpr ⟨L,hL,(ih L hL (childEmpty L hL)).symm ▸ hQ⟩

/-- A finite region cover remains a cover under regularized clipping.
At a point of the parent interior, interior points of an incident child
approach through the open clipping region. -/
theorem clipped_cover {ι : Type*} (C : Finset ι) (Q : ι → Region)
    {P R : Region} (reg : ∀ i ∈ C, IsRegion (Q i)) (cover : (⋃ i ∈ C, Q i) = P) :
    (⋃ i ∈ C, closure (interior (R ∩ Q i))) = closure (interior (R ∩ P)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi,inClip⟩ := Set.mem_iUnion₂.mp hx
    have contained : Q i ⊆ P := by
      rw [← cover]
      exact fun _ h => Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
    exact closure_mono (interior_mono (Set.inter_subset_inter_right _ contained)) inClip
  · apply closure_minimal _ (C.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
    intro x hx
    rw [interior_inter] at hx
    have inUnion : x ∈ ⋃ i ∈ C, Q i := cover.symm ▸ interior_subset hx.2
    obtain ⟨i,hi,inQ⟩ := Set.mem_iUnion₂.mp inUnion
    rw [← region_closure_interior (reg i hi)] at inQ
    have here : x ∈ interior R ∩ closure (interior (Q i)) := ⟨hx.1,inQ⟩
    have close := isOpen_interior.inter_closure here
    rw [← interior_inter] at close
    exact Set.mem_iUnion₂.mpr ⟨i,hi,close⟩

/-- A region tree can be clipped to a region, with the exact image of its
leaf regions and a uniform bound on the charges at clipped splits. -/
theorem clipped_tree {W : ℕ} {P R : Region} {V : Set Region}
    (t : RegionTree W P V) (reg : IsRegion R) :
    RegionTree ((W+2) * (2*(sides R+W)^2)) (closure (interior (R ∩ P)))
      ((fun Q => closure (interior (R ∩ Q))) '' V) := by
  let φ (Q : Region) := closure (interior (R ∩ Q))
  let k := 2*(sides R+W)^2
  have clippedPrice (Q : Region) (hQ : IsRegion Q) (price : sides Q ≤ W) : sides (φ Q) ≤ k :=
    (clip_sides reg hQ).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_left price _) 2))
  change RegionTree ((W+2)*k) (φ P) (φ '' V)
  induction t with
  | leaf P host price =>
    rw [Set.image_singleton]
    exact RegionTree.leaf _ (clip_region reg host)
      ((clippedPrice P host price).trans (Nat.le_mul_of_pos_left k (by omega)))
  | split P C V host nonempty cover apart budget below ih =>
    let C' := C.image φ
    let V' (S : Region) := ⋃ Q ∈ C, ⋃ _ : φ Q = S, φ '' V Q
    have childRegion (Q : Region) (hQ : Q ∈ C) := tree_root_region (below Q hQ)
    have childPrice (Q : Region) (hQ : Q ∈ C) : sides Q ≤ W := by
      have part := Finset.single_le_sum (f := fun Q => sides Q) (fun _ _ => Nat.zero_le _) hQ
      omega
    have childInterior (Q : Region) (hQ : Q ∈ C) : interior (φ Q) ⊆ interior Q := by
      change interior (closure (interior (R ∩ Q))) ⊆ interior Q
      rw [clip_interior reg (childRegion Q hQ)]
      exact Set.inter_subset_right
    have collisions {Q K : Region} (hQ : Q ∈ C) (hK : K ∈ C) (same : φ Q = φ K)
        (different : Q ≠ K) : φ Q = ∅ := by
      have separate := (apart hQ hK different).mono (childInterior Q hQ) (childInterior K hK)
      rw [← same] at separate
      have empty : interior (φ Q) = ∅ := disjoint_self.mp separate
      have regular : closure (interior (φ Q)) = φ Q :=
        region_closure_interior (clip_region reg (childRegion Q hQ))
      rw [← regular, empty, closure_empty]
    have atChild (Q : Region) (hQ : Q ∈ C) : V' (φ Q) = φ '' V Q := by
      ext x
      constructor
      · intro hx
        obtain ⟨K,hK,rest⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨same,mem⟩ := Set.mem_iUnion.mp rest
        by_cases eq : K = Q
        · exact eq ▸ mem
        have empK := collisions hK hQ same eq
        have empQ := same.symm.trans empK
        rw [tree_empty_leaves (ih K hK) empK] at mem
        rw [tree_empty_leaves (ih Q hQ) empQ]
        exact mem
      · intro hx
        exact Set.mem_iUnion₂.mpr ⟨Q,hQ,Set.mem_iUnion.mpr ⟨rfl,hx⟩⟩
    have leafImage : (⋃ S ∈ C', V' S) = φ '' (⋃ Q ∈ C, V Q) := by
      ext x
      constructor
      · intro hx
        obtain ⟨S,hS,mem⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hS
        rw [atChild Q hQ] at mem
        obtain ⟨z,hz,rfl⟩ := mem
        exact ⟨z, Set.mem_iUnion₂.mpr ⟨Q,hQ,hz⟩, rfl⟩
      · rintro ⟨z,hz,rfl⟩
        obtain ⟨Q,hQ,mem⟩ := Set.mem_iUnion₂.mp hz
        refine Set.mem_iUnion₂.mpr ⟨φ Q, Finset.mem_image_of_mem _ hQ, ?_⟩
        rw [atChild Q hQ]
        exact ⟨z,mem,rfl⟩
    rw [← leafImage]
    refine RegionTree.split (φ P) C' V' (clip_region reg host) (nonempty.image φ) ?_ ?_ ?_ ?_
    · have clipped : (⋃ Q ∈ C, φ Q) = φ P := clipped_cover C id childRegion cover
      rw [← clipped]
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨Q,hQ,mem⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hQ
        exact Set.mem_iUnion₂.mpr ⟨K,hK,mem⟩
      · intro x hx
        obtain ⟨Q,hQ,mem⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨φ Q, Finset.mem_image_of_mem _ hQ,mem⟩
    · intro Q hQ K hK different
      obtain ⟨Q',hQ',rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨K',hK',rfl⟩ := Finset.mem_image.mp hK
      have ne : Q' ≠ K' := fun eq => different (congrArg φ eq)
      exact (apart hQ' hK' ne).mono (childInterior Q' hQ') (childInterior K' hK')
    · have parentPrice : sides P ≤ W := by omega
      have childCount := child_count C childRegion
      have imageCount : C'.card ≤ W+1 := Finset.card_image_le.trans (childCount.trans (by omega))
      have sum : ∑ Q ∈ C', sides Q ≤ C'.card * k := by
        calc
          _ ≤ ∑ Q ∈ C', k := Finset.sum_le_sum (fun Q hQ => by
            obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hQ
            exact clippedPrice K (childRegion K hK) (childPrice K hK))
          _ = C'.card * k := by simp
      calc
        sides (φ P) + ∑ Q ∈ C', sides Q ≤ k + C'.card*k :=
          Nat.add_le_add (clippedPrice P host parentPrice) sum
        _ = (C'.card+1)*k := by ring
        _ ≤ (W+2)*k := Nat.mul_le_mul_right k (by omega)
    · intro Q hQ
      obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hQ
      rw [atChild K hK]
      exact ih K hK

end Lax610153Proofs
