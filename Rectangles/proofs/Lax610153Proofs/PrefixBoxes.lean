import Lax610153Proofs.SegmentBoxes

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines

/-- A single choice of correction boxes preserves every strict inside and
outside status of each segment for a finite family of closed prefixes. -/
theorem segment_boxes_for_prefixes {ι κ : Type} {S : ι → Segment} {V : Finset ι}
    {B : Box ℝ} (input : Free S V B) (O : ι → Region) (openO : ∀ i ∈ V, IsOpen (O i))
    (inside : ∀ i ∈ V, points (S i) ⊆ O i) (K : Finset κ) (P : κ → Region)
    (closed : ∀ k ∈ K, IsClosed (P k)) :
    ∃ H : ι → Box ℝ,
      (V : Set ι).PairwiseDisjoint (fun i => boxSet (H i)) ∧
      ∀ i ∈ V, proper (H i) ∧ points (S i) ⊆ interior (boxSet (H i)) ∧ boxSet (H i) ⊆ O i ∧
        ∀ k ∈ K,
          (points (S i) ⊆ interior (P k) → boxSet (H i) ⊆ interior (P k)) ∧
          (Disjoint (points (S i)) (P k) → Disjoint (boxSet (H i)) (P k)) := by
  classical
  let early (i : ι) := K.filter (fun k => points (S i) ⊆ interior (P k))
  let late (i : ι) := K.filter (fun k => Disjoint (points (S i)) (P k))
  let A (i : ι) := O i ∩ (⋂ k ∈ early i, interior (P k)) ∩ (⋂ k ∈ late i, (P k)ᶜ)
  have openA (i : ι) (hi : i ∈ V) : IsOpen (A i) :=
    ((openO i hi).inter (isOpen_biInter_finset (fun _ _ => isOpen_interior))).inter
      (isOpen_biInter_finset fun k hk => (closed k (Finset.mem_filter.mp hk).1).isOpen_compl)
  have contains (i : ι) (hi : i ∈ V) : points (S i) ⊆ A i := by
    intro z hz
    refine ⟨⟨inside i hi hz, Set.mem_iInter₂.mpr fun _ hk => (Finset.mem_filter.mp hk).2 hz⟩,
      Set.mem_iInter₂.mpr fun _ hk => Set.disjoint_left.mp (Finset.mem_filter.mp hk).2 hz⟩
  obtain ⟨H, each, apart⟩ := segment_boxes input A openA contains
  refine ⟨H, apart, fun i hi => ?_⟩
  obtain ⟨properH, strict, sub⟩ := each i hi
  refine ⟨properH, strict, fun _ hz => (sub hz).1.1, fun k hk => ⟨?_, ?_⟩⟩
  · intro earlier z hz
    exact Set.mem_iInter₂.mp (sub hz).1.2 k (Finset.mem_filter.mpr ⟨hk, earlier⟩)
  · intro later
    exact Set.disjoint_left.mpr (fun _ hz => Set.mem_iInter₂.mp (sub hz).2 k
      (Finset.mem_filter.mpr ⟨hk, later⟩))

end Lax610153Proofs
