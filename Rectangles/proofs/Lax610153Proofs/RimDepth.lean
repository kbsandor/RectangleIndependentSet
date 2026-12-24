import Lax610153.PlanarBags
import Lax610153Proofs.RimComplete
import Lax610153Proofs.RimGraph
import Lax610153Proofs.RimSpanning

namespace Lax610153Proofs
open Lax610153.PlanarBags
open Lax610153.Definitions Lax610153.Regions Lax610153.Rim Lax610153.Ranking

/-- The completed edge-adjacency graph admits a rooted spanning tree
of depth at most three times the complement-tile bound plus the
number of original tiles without a positive-length rim contact. -/
theorem rim_depth {P : Region} {V A : Finset Region} {B : Box ℝ}
    (complete : CompleteRim P V B A) (g : ℕ) (miss : (misses P (V : Set Region)).ncard ≤ g) :
    ∃ (T : SimpleGraph ↥(A ∪ V : Finset Region)) (root : ↥(A ∪ V : Finset Region)),
      T ≤ tileGraph (A ∪ V) ∧ T.IsTree ∧
        ∀ x, ∃ p : T.Walk root x, p.IsPath ∧ p.length ≤ 3*(sides P+8)+g := by
  classical
  let W := A ∪ V
  let added := W.attach.filter (fun x => x.val ∈ A)
  let rare := W.attach.filter (fun x => x.val ∈ misses P (V : Set Region))
  have connected : (tileGraph W).Connected := tile_graph_connected W complete.frame
    (fun x hx => (complete.regular x hx).1)
    (fun x hx => (complete.regular x hx).2.nonempty) complete.cover complete.apart
  have valInjective : Function.Injective (Subtype.val : ↥W → Region) := Subtype.val_injective
  have addBound : added.card ≤ A.card := by
    have sub : added.image Subtype.val ⊆ A := by
      rintro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_image_of_injective _ valInjective] using Finset.card_le_card sub
  have rareBound : rare.card ≤ g := by
    have fin : (misses P (V : Set Region)).Finite :=
      V.finite_toSet.subset (fun _ h => h.1)
    have sub : (rare.image Subtype.val : Set Region) ⊆ misses P (V : Set Region) := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hx).2
    have count := (Set.ncard_le_ncard sub fin).trans miss
    simpa only [Set.ncard_coe_finset,Finset.card_image_of_injective _ valInjective] using count
  have dominated (x : ↥W) (notAdded : x ∉ added) (notRare : x ∉ rare) :
      ∃ y ∈ added, (tileGraph W).Adj x y := by
    have fromV : x.val ∈ V := (Finset.mem_union.mp x.property).resolve_left
      (fun ha => notAdded (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,ha⟩))
    have touch : x.val ∉ misses P (V : Set Region) :=
      fun ht => notRare (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,ht⟩)
    obtain ⟨q,hq,e,sub⟩ := rim_complete_dominates complete fromV touch
    let y : ↥W := ⟨q,Finset.mem_union_left _ hq⟩
    have member : y ∈ added := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hq⟩
    have different : x ≠ y := fun eq => notAdded (eq.symm ▸ member)
    exact ⟨y,member,different,e,sub⟩
  obtain ⟨root⟩ := connected.nonempty
  obtain ⟨T,sub,tree,paths⟩ := rim_rooted_tree connected added rare dominated root
  refine ⟨T,root,sub,tree,fun x => ?_⟩
  obtain ⟨p,valid,depth⟩ := paths x
  have size := addBound.trans complete.addedCount
  exact ⟨p,valid,depth.trans (Nat.add_le_add (Nat.mul_le_mul_left 3 size) rareBound)⟩

end Lax610153Proofs
