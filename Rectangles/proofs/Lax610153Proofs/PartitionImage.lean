import Lax610153Proofs.ChamberInterior

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.CellGrid Lax610153.PlaneNet
open scoped Classical

/-- A cell partition into chambers induces a covering of the mosaic by
regions with preconnected and pairwise disjoint interiors. -/
theorem partition_image {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {H : Net} {J : Finset (Finset Site)} (ne : J.Nonempty)
    (sub : ∀ C ∈ J, C ⊆ W ∧ chamber H C) (eq : J.biUnion id = W)
    (dis : (J : Set (Finset Site)).PairwiseDisjoint id) :
    let R := J.image (mosaic f g)
    R.Nonempty ∧ (∀ K ∈ R, K ⊆ mosaic f g W) ∧
      (∀ z ∈ mosaic f g W, ∃ K ∈ R, z ∈ K) ∧
      (R : Set Region).PairwiseDisjoint interior ∧ ∀ K ∈ R, IsPreconnected (interior K) := by
  classical
  let R := J.image (mosaic f g)
  change R.Nonempty ∧ (∀ K ∈ R, K ⊆ mosaic f g W) ∧
    (∀ z ∈ mosaic f g W, ∃ K ∈ R, z ∈ K) ∧
    (R : Set Region).PairwiseDisjoint interior ∧ ∀ K ∈ R, IsPreconnected (interior K)
  refine ⟨ne.image _, ?_, ?_, ?_, ?_⟩
  · intro K hK z hz
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨a, ha, inCell⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨a, (sub C hC).1 ha, inCell⟩
  · intro z hz
    obtain ⟨a, ha, inCell⟩ := Set.mem_iUnion₂.mp hz
    have member : a ∈ J.biUnion id := eq.symm ▸ ha
    obtain ⟨C, hC, inC⟩ := Finset.mem_biUnion.mp member
    exact ⟨mosaic f g C, Finset.mem_image_of_mem _ hC,
      Set.mem_iUnion₂.mpr ⟨a,inC,inCell⟩⟩
  · intro K hK L hL different
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hL
    refine chamber_apart hf hg (dis hC hD ?_)
    exact fun same => different (congrArg (mosaic f g) same)
  · intro K hK
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hK
    exact chamber_connected hf hg (sub C hC).2

/-- Each vertex of the drawing lies on the closed link of an incident edge. -/
theorem lines_point {f g : ℤ → ℝ} {H : Net} {v : Site} (mem : v ∈ support H) :
    node f g v ∈ lines f g H := by
  obtain ⟨w, edge⟩ := mem
  exact ⟨v,w,edge,Set.left_mem_uIcc⟩

end Lax610153Proofs
