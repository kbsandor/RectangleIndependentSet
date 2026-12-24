import Lax610153.SegmentTrees
import Lax610153Proofs.FreeBands

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.SegmentTrees
open scoped Classical

/-- The leaf regions cover the root and have pairwise disjoint interiors. -/
theorem tree_leaf_partition {W : ℕ} {P : Region} {V : Set Region} (t : RegionTree W P V) :
    (⋃ R ∈ V, R) = P ∧ V.PairwiseDisjoint interior := by
  induction t with
  | leaf P _ _ => exact ⟨by simp, Set.pairwiseDisjoint_singleton _ _⟩
  | split P children V _ _ cover apart _ _ ih =>
    have inside {Q R : Region} (hQ : Q ∈ children) (hR : R ∈ V Q) : R ⊆ Q :=
      fun _ hx => (ih Q hQ).1 ▸ Set.mem_iUnion₂.mpr ⟨R,hR,hx⟩
    refine ⟨?_,?_⟩
    · rw [← cover]
      ext p
      constructor
      · intro hp
        obtain ⟨R,hR,hp⟩ := Set.mem_iUnion₂.mp hp
        obtain ⟨Q,hQ,hR⟩ := Set.mem_iUnion₂.mp hR
        exact Set.mem_iUnion₂.mpr ⟨Q,hQ,inside hQ hR hp⟩
      · intro hp
        obtain ⟨Q,hQ,hp⟩ := Set.mem_iUnion₂.mp hp
        rw [← (ih Q hQ).1] at hp
        obtain ⟨R,hR,hp⟩ := Set.mem_iUnion₂.mp hp
        exact Set.mem_iUnion₂.mpr ⟨R,Set.mem_iUnion₂.mpr ⟨Q,hQ,hR⟩,hp⟩
    · intro L hL R hR distinct
      obtain ⟨X,hX,hL⟩ := Set.mem_iUnion₂.mp hL
      obtain ⟨Y,hY,hR⟩ := Set.mem_iUnion₂.mp hR
      by_cases same : X = Y
      · subst Y
        exact (ih X hX).2 hL hR distinct
      · exact (apart hX hY same).mono (interior_mono (inside hX hL)) (interior_mono (inside hY hR))

theorem tree_leaf_subset {W : ℕ} {P : Region} {V : Set Region} (t : RegionTree W P V)
    {R : Region} (hR : R ∈ V) : R ⊆ P :=
  fun _ hp => (tree_leaf_partition t).1 ▸ Set.mem_iUnion₂.mpr ⟨R,hR,hp⟩

/-- Attach a new region tree at every leaf using the same width budget.
The resulting leaves are the union of all attached leaf sets. -/
theorem tree_graft {W : ℕ} {P : Region} {V : Set Region} (t : RegionTree W P V)
    (U : Region → Set Region) (below : ∀ R ∈ V, RegionTree W R (U R)) :
    RegionTree W P (⋃ R ∈ V, U R) := by
  induction t with
  | leaf P _ _ =>
    simpa only [Set.biUnion_singleton] using below P (Set.mem_singleton P)
  | split P children V reg ne cover apart budget _ ih =>
    let grafted (Q : Region) := ⋃ R ∈ V Q, U R
    have union : (⋃ Q ∈ children, grafted Q) = ⋃ R ∈ (⋃ Q ∈ children, V Q), U R := by
      ext L
      constructor
      · intro hL
        obtain ⟨Q,hQ,hL⟩ := Set.mem_iUnion₂.mp hL
        obtain ⟨R,hR,hL⟩ := Set.mem_iUnion₂.mp hL
        exact Set.mem_iUnion₂.mpr ⟨R,Set.mem_iUnion₂.mpr ⟨Q,hQ,hR⟩,hL⟩
      · intro hL
        obtain ⟨R,hR,hL⟩ := Set.mem_iUnion₂.mp hL
        obtain ⟨Q,hQ,hR⟩ := Set.mem_iUnion₂.mp hR
        exact Set.mem_iUnion₂.mpr ⟨Q,hQ,Set.mem_iUnion₂.mpr ⟨R,hR,hL⟩⟩
    rw [← union]
    exact RegionTree.split P children grafted reg ne cover apart budget
      (fun Q hQ => ih Q hQ fun R hR => below R (Set.mem_iUnion₂.mpr ⟨Q,hQ,hR⟩))

/-- Local isolation trees combine when every segment lies wholly inside
a leaf of the upper tree. Nonempty segments assigned to different upper
leaves remain distinguishable after grafting. -/
theorem isolate_graft {ι : Type} {S : ι → Segment} {T : Finset ι}
    {W : ℕ} {P : Region} {V : Set Region} (t : RegionTree W P V)
    (located : ∀ a ∈ T, ∃ R ∈ V, points (S a) ⊆ interior R)
    (below : ∀ R ∈ V, isolates S (T.filter fun a => points (S a) ⊆ interior R) R W) :
    isolates S T P W := by
  classical
  choose! host hostMem hostInside using located
  choose! U leaf trees distinct within using below
  let pick (a : ι) := leaf (host a) a
  have inFilter (a : ι) (ha : a ∈ T) :
      a ∈ T.filter (fun b => points (S b) ⊆ interior (host a)) :=
    Finset.mem_filter.mpr ⟨ha,hostInside a ha⟩
  have selected (a : ι) (ha : a ∈ T) :
      pick a ∈ U (host a) ∧ points (S a) ⊆ interior (pick a) :=
    within (host a) (hostMem a ha) a (inFilter a ha)
  refine ⟨⋃ R ∈ V, U R,pick,tree_graft t U trees,?_,?_⟩
  · intro a ha b hb sameLeaf
    by_cases sameHost : host a = host b
    · have inSame : b ∈ T.filter (fun x => points (S x) ⊆ interior (host a)) :=
        sameHost.symm ▸ inFilter b hb
      apply distinct (host a) (hostMem a ha) (inFilter a ha) inSame
      exact sameLeaf.trans (congrArg (fun R => leaf R b) sameHost.symm)
    · obtain ⟨p,hp⟩ := segment_nonempty (S a)
      have near : p ∈ interior (pick a) := (selected a ha).2 hp
      have other : p ∈ interior (pick b) := sameLeaf ▸ near
      have sub : pick b ⊆ host b := tree_leaf_subset (trees (host b) (hostMem b hb)) (selected b hb).1
      exact (Set.disjoint_left.mp ((tree_leaf_partition t).2 (hostMem a ha) (hostMem b hb) sameHost)
        (hostInside a ha hp) (interior_mono sub other)).elim
  · intro a ha
    exact ⟨Set.mem_iUnion₂.mpr ⟨host a,hostMem a ha,(selected a ha).1⟩,(selected a ha).2⟩

end Lax610153Proofs
