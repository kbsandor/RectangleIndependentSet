import Lax610153.GridIndex

/-!
# Boundary edges and circulation of finite grid partitions
-/

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex
open scoped Classical

private theorem boundary_biUnion {α : Type} (J : Finset α) (Y : α → Finset Site) {u v : Site}
    (boundary : ¬ (u ∈ J.biUnion Y ↔ v ∈ J.biUnion Y)) :
    ∃ j ∈ J, ¬ (u ∈ Y j ↔ v ∈ Y j) := by
  by_contra none
  have agreement (j : α) (hj : j ∈ J) : u ∈ Y j ↔ v ∈ Y j :=
    of_not_not (fun different => none ⟨j, hj, different⟩)
  apply boundary
  constructor
  · intro here
    obtain ⟨j, hj, hu⟩ := Finset.mem_biUnion.mp here
    exact Finset.mem_biUnion.mpr ⟨j, hj, (agreement j hj).mp hu⟩
  · intro there
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.mp there
    exact Finset.mem_biUnion.mpr ⟨j, hj, (agreement j hj).mpr hv⟩

/-- Every boundary edge of the union occurs on the boundary of a
member of the union. -/
theorem edge_children {α : Type} (J : Finset α) (Y : α → Finset Site) {u v : Site}
    (he : edge (J.biUnion Y) u v) : ∃ j ∈ J, edge (Y j) u v := by
  rcases he with ⟨h, eq⟩ | ⟨h, eq⟩ | ⟨h, eq⟩ | ⟨h, eq⟩
  · obtain ⟨j, hj, atJ⟩ := boundary_biUnion J Y h
    exact ⟨j, hj, Or.inl ⟨atJ, eq⟩⟩
  · obtain ⟨j, hj, atJ⟩ := boundary_biUnion J Y h
    exact ⟨j, hj, Or.inr (Or.inl ⟨atJ, eq⟩)⟩
  · obtain ⟨j, hj, atJ⟩ := boundary_biUnion J Y h
    exact ⟨j, hj, Or.inr (Or.inr (Or.inl ⟨atJ, eq⟩))⟩
  · obtain ⟨j, hj, atJ⟩ := boundary_biUnion J Y h
    exact ⟨j, hj, Or.inr (Or.inr (Or.inr ⟨atJ, eq⟩))⟩

/-- A partition of the occupied cells splits the circulation into the
circulations of its parts, even if they share boundary vertices. -/
theorem circulation_sum {α : Type} (J : Finset α) (Y : α → Finset Site) (c : Site → Color)
    (apart : (J : Set α).PairwiseDisjoint Y) :
    circulation (J.biUnion Y) c = ∑ j ∈ J, circulation (Y j) c := by
  simp only [circulation, Finset.sum_biUnion apart]

private theorem boundary_inter (A B : Finset Site) {u v : Site}
    (boundary : ¬ (u ∈ A ∩ B ↔ v ∈ A ∩ B)) :
    ¬ (u ∈ A ↔ v ∈ A) ∨ ¬ (u ∈ B ↔ v ∈ B) := by
  by_cases sameA : u ∈ A ↔ v ∈ A
  · refine Or.inr fun sameB => boundary ?_
    simpa only [Finset.mem_inter] using and_congr sameA sameB
  · exact Or.inl sameA

/-- Clipping a grid region introduces no boundary edge outside the
boundaries of its two input regions. -/
theorem edge_clip (A B : Finset Site) {u v : Site} (he : edge (A ∩ B) u v) :
    edge A u v ∨ edge B u v := by
  rcases he with ⟨h, eq⟩ | ⟨h, eq⟩ | ⟨h, eq⟩ | ⟨h, eq⟩
  · exact (boundary_inter A B h).imp (fun hA => Or.inl ⟨hA, eq⟩) (fun hB => Or.inl ⟨hB, eq⟩)
  · exact (boundary_inter A B h).imp
      (fun hA => Or.inr (Or.inl ⟨hA, eq⟩)) (fun hB => Or.inr (Or.inl ⟨hB, eq⟩))
  · exact (boundary_inter A B h).imp
      (fun hA => Or.inr (Or.inr (Or.inl ⟨hA, eq⟩))) (fun hB => Or.inr (Or.inr (Or.inl ⟨hB, eq⟩)))
  · exact (boundary_inter A B h).imp
      (fun hA => Or.inr (Or.inr (Or.inr ⟨hA, eq⟩))) (fun hB => Or.inr (Or.inr (Or.inr ⟨hB, eq⟩)))

theorem edge_swap (W : Finset Site) : ∀ x y, edge W x y → edge W y x := by
  intro x y he
  rcases he with eastward | westward | northward | southward
  · exact Or.inr (Or.inl eastward)
  · exact Or.inl westward
  · exact Or.inr (Or.inr (Or.inr northward))
  · exact Or.inr (Or.inr (Or.inl southward))

/-- Enlarging the edge relation preserves direct contacts and contacts
through a component of free vertices. -/
theorem joined_mono {α : Type} {G H : α → α → Prop} {fixed : α → Prop} {p q : α}
    (sub : ∀ x y, G x y → H x y) (h : joined G fixed p q) : joined H fixed p q := by
  have steps {x y : α} (path : freeSteps G fixed x y) : freeSteps H fixed x y :=
    Relation.ReflTransGen.mono
      (fun a b (h : G a b ∧ ¬ fixed a ∧ ¬ fixed b) => ⟨sub a b h.1, h.2⟩) x y path
  have transfer {x y : α} (adj : contact G fixed x y) : contact H fixed x y := by
    obtain ⟨hy, z, path, last⟩ := adj
    exact ⟨hy, z, steps path, sub z y last⟩
  rcases h with ⟨hp, hq, he⟩ | ⟨x, hx, hp, hq⟩
  · exact Or.inl ⟨hp, hq, sub p q he⟩
  · exact Or.inr ⟨x, hx, transfer hp, transfer hq⟩

end Lax610153Proofs
