import Lax610153Proofs.SlabGrid
import Mathlib.Order.Preorder.Finite

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Panels
open scoped Classical

theorem region_isClosed {P : Region} (h : IsRegion P) : IsClosed P := by
  obtain ⟨k, boxes, _, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.prod isClosed_Icc

theorem region_closure_interior {P : Region} (h : IsRegion P) : closure (interior P) = P := by
  have sub := closure_minimal interior_subset (region_isClosed h)
  refine Set.Subset.antisymm sub ?_
  obtain ⟨k, boxes, properBoxes, rfl⟩ := h
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  have subBox : boxSet (boxes i) ⊆ ⋃ j, boxSet (boxes j) :=
    Set.subset_iUnion (fun j => boxSet (boxes j)) i
  have eq : closure (interior (boxSet (boxes i))) = boxSet (boxes i) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo (properBoxes i).1.ne, closure_Ioo (properBoxes i).2.ne]
  exact closure_mono (interior_mono subBox) (eq.symm ▸ hi)

private theorem region_as_boxes {P : Region} (h : IsRegion P) :
    ∃ F : Set Cell, F.Finite ∧ (∀ R ∈ F, proper R) ∧ P = area F := by
  obtain ⟨k, boxes, properBoxes, rfl⟩ := h
  refine ⟨Set.range boxes, Set.finite_range _, ?_, ?_⟩
  · rintro Q ⟨i, rfl⟩
    exact properBoxes i
  · ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion₂.mpr ⟨boxes i, Set.mem_range_self i, hi⟩
    · intro hp
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem region_slab {R S : Region} (hR : IsRegion R) (hS : IsRegion S) :
    IsRegion (closure (R \ S)) := by
  obtain ⟨F, finF, _, rfl⟩ := region_as_boxes hS
  obtain ⟨G, finG, properG, rfl⟩ := region_as_boxes hR
  exact (rectangle_difference_complexity F G finF finG properG).1

/-- An open slab formed after a closed-region cut misses even the cut's
boundary. A region is the closure of its interior. -/
theorem slab_interior_avoids {R S : Region} (hS : IsRegion S) :
    Disjoint (interior (closure (R \ S))) S := by
  have d : Disjoint (R \ S) (interior S) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  have di := (d.closure_left isOpen_interior).mono_left interior_subset
  simpa only [region_closure_interior hS] using di.closure_right isOpen_interior

/-- Cutting a host by a nested subregion preserves the full closed host. -/
theorem slab_union {R S : Region} (hR : IsClosed R) (le : S ⊆ R) :
    closure (R \ S) ∪ S = R := by
  refine Set.Subset.antisymm
    (Set.union_subset (closure_minimal Set.sdiff_subset hR) le) ?_
  intro p hp
  by_cases inS : p ∈ S
  · exact Or.inr inS
  · exact Or.inl (subset_closure ⟨hp, inS⟩)

/-- A binary peeling tree. At a cut, the closed remainder is a leaf and
the cut region is the root of the remaining tree. -/
inductive SlabPeeling (U : Finset Region) : Region → Finset Region → Prop
  | leaf (P : Region) (host : IsRegion P) : SlabPeeling U P {P}
  | split {P R : Region} {V : Finset Region} (cut : R ∈ U)
      (host : IsRegion P) (part : IsRegion R) (sub : R ⊆ P)
      (next : SlabPeeling U R V) :
      SlabPeeling U P (insert (closure (P \ R)) V)

theorem SlabPeeling.mono {U U' V : Finset Region} {P : Region}
    (tree : SlabPeeling U P V) (h : U ⊆ U') : SlabPeeling U' P V := by
  induction tree with
  | leaf P host => exact .leaf P host
  | split cut host part sub _ ih => exact .split (h cut) host part sub ih

private theorem cut_mem {U : Finset Region} {P R T : Region} (hR : R ∈ U)
    (hT : T ∈ insert ∅ (insert R (U.erase R))) :
    T ∈ insert ∅ (insert P U) := by
  simp only [Finset.mem_insert, Finset.mem_erase] at hT ⊢
  rcases hT with rfl | rfl | hT
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hR)
  · exact Or.inr (Or.inr hT.2)

/-- Successively peeling the maximal remaining cut yields closed slabs with
disjoint interiors. Each slab interior lies strictly on one side of every
cut, even when a cut agrees with the host or is empty. -/
theorem slab_chain_peeling (U : Finset Region) {P : Region} (host : IsRegion P)
    (cut : ∀ R ∈ U, IsRegion R) (sub : ∀ R ∈ U, R ⊆ P)
    (nested : ∀ R ∈ U, ∀ S ∈ U, R ⊆ S ∨ S ⊆ R) :
    ∃ V : Finset Region,
      V.card ≤ U.card + 1 ∧
      (∀ T ∈ V, IsRegion T ∧ ∃ R ∈ insert ∅ (insert P U), ∃ S ∈ insert ∅ (insert P U),
        S ⊆ R ∧ T = closure (R \ S)) ∧
      (V : Set Region).PairwiseDisjoint interior ∧ (⋃ T ∈ V, T) = P ∧
      (∀ T ∈ V, ∀ R ∈ U, interior T ⊆ interior R ∨ Disjoint (interior T) R) ∧
      SlabPeeling U P V := by
  rcases U.eq_empty_or_nonempty with emp | non
  · subst U
    refine ⟨{P}, by simp, ?_, ?_, by simp, by simp, .leaf P host⟩
    · intro T hT
      have eq := Finset.mem_singleton.mp hT
      subst T
      exact ⟨host, P, by simp, ∅, by simp, Set.empty_subset _, by
        simp only [Set.sdiff_empty, (region_isClosed host).closure_eq]⟩
    · simp
  obtain ⟨R, hR, maximal⟩ := U.exists_maximal non
  have cap (S : Region) (hS : S ∈ U) : S ⊆ R :=
    (nested S hS R hR).elim id (maximal hS)
  obtain ⟨V, count, pieces, apart, cover, sides, tree⟩ := slab_chain_peeling (U.erase R) (cut R hR)
    (fun S hS => cut S (Finset.mem_of_mem_erase hS))
    (fun S hS => cap S (Finset.mem_of_mem_erase hS))
    (fun S hS T hT => nested S (Finset.mem_of_mem_erase hS) T (Finset.mem_of_mem_erase hT))
  let D := closure (P \ R)
  have inR (T : Region) (hT : T ∈ V) : T ⊆ R := by
    rw [← cover]
    intro p hp
    exact Set.mem_iUnion₂.mpr ⟨T, hT, hp⟩
  have avoid : Disjoint (interior D) R := slab_interior_avoids (cut R hR)
  refine ⟨insert D V, ?_, ?_, ?_, ?_, ?_, .split hR host (cut R hR) (sub R hR)
    (tree.mono (fun _ h => Finset.mem_of_mem_erase h))⟩
  · have predCount := Finset.card_erase_add_one hR
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨region_slab host (cut R hR), P, by simp, R, by simp [hR], sub R hR, rfl⟩
    · obtain ⟨reg, S, hS, Q, hQ, le, eq⟩ := pieces T hT
      exact ⟨reg, S, cut_mem hR hS, Q, cut_mem hR hQ, le, eq⟩
  · rw [Finset.coe_insert]
    exact apart.insert fun T hT _ => avoid.mono_right (interior_subset.trans (inR T hT))
  · rw [Finset.set_biUnion_insert, cover]
    exact slab_union (region_isClosed host) (sub R hR)
  · intro T hT S hS
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact Or.inr (avoid.mono_right (cap S hS))
    · by_cases eq : S = R
      · exact Or.inl (eq ▸ interior_mono (inR T hT))
      · exact sides T hT S (Finset.mem_erase.mpr ⟨eq, hS⟩)
termination_by U.card
decreasing_by exact Finset.card_erase_lt_of_mem hR

/-- The slab family together with its partition and cut-avoidance properties. -/
theorem slab_chain (U : Finset Region) {P : Region} (host : IsRegion P)
    (cut : ∀ R ∈ U, IsRegion R) (sub : ∀ R ∈ U, R ⊆ P)
    (nested : ∀ R ∈ U, ∀ S ∈ U, R ⊆ S ∨ S ⊆ R) :
    ∃ V : Finset Region,
      V.card ≤ U.card + 1 ∧
      (∀ T ∈ V, IsRegion T ∧ ∃ R ∈ insert ∅ (insert P U), ∃ S ∈ insert ∅ (insert P U),
        S ⊆ R ∧ T = closure (R \ S)) ∧
      (V : Set Region).PairwiseDisjoint interior ∧ (⋃ T ∈ V, T) = P ∧
      (∀ T ∈ V, ∀ R ∈ U, interior T ⊆ interior R ∨ Disjoint (interior T) R) := by
  obtain ⟨V, count, pieces, apart, cover, sides, _⟩ := slab_chain_peeling U host cut sub nested
  exact ⟨V, count, pieces, apart, cover, sides⟩

end Lax610153Proofs
