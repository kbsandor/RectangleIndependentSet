import Lax610153Proofs.SlabChain
import Mathlib.Logic.Equiv.Fin.Basic

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

private theorem interior_of_clipped {S : Region} (closed : IsClosed S) :
    interior (closure (interior S)) = interior S :=
  Set.Subset.antisymm (interior_mono closed.closure_interior_subset)
    isOpen_interior.subset_interior_closure

/-- Touching pieces may disappear after clipping, but the open
intersection is unchanged. -/
theorem clip_interior {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    interior (closure (interior (P ∩ Q))) = interior P ∩ interior Q :=
  (interior_of_clipped ((region_isClosed p).inter (region_isClosed q))).trans interior_inter

/-- A regularized intersection is again a region, even when two
rectangles meet only at an edge or a point. -/
theorem clip_region {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    IsRegion (closure (interior (P ∩ Q))) := by
  let removed := closure (P \ Q)
  let D := closure (P \ removed)
  have region : IsRegion D := region_slab p (region_slab p q)
  have inside : D ⊆ P ∩ Q := by
    refine closure_minimal ?_ ((region_isClosed p).inter (region_isClosed q))
    rintro x ⟨inP, outRemoved⟩
    refine ⟨inP, ?_⟩
    by_contra outQ
    exact outRemoved (subset_closure ⟨inP, outQ⟩)
  have apart : Disjoint (P \ Q) (interior Q) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  have outside : Disjoint removed (interior Q) :=
    apart.closure_left isOpen_interior
  have removedAvoided : interior (P ∩ Q) ⊆ P \ removed := by
    rw [interior_inter]
    rintro x ⟨inP, inQ⟩
    exact ⟨interior_subset inP, fun hit => Set.disjoint_left.mp outside hit inQ⟩
  have eq : closure (interior (P ∩ Q)) = D := by
    refine Set.Subset.antisymm (closure_mono removedAvoided) ?_
    rw [← region_closure_interior region]
    exact closure_mono (interior_mono inside)
  exact eq.symm ▸ region

/-- A nonempty finite family can be clipped simultaneously. -/
theorem clip_family {ι : Type*} (F : Finset ι) (R : ι → Region)
    (reg : ∀ i ∈ F, IsRegion (R i)) (ne : F.Nonempty) :
    IsRegion (closure (interior (⋂ i ∈ F, R i))) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i =>
    have regI := reg i (Finset.mem_singleton_self i)
    simpa only [Finset.set_biInter_singleton, region_closure_interior regI] using regI
  | @cons i T outside nonempty ih =>
    rw [Finset.cons_eq_insert] at reg ⊢
    let S := ⋂ j ∈ T, R j
    have old := fun j hj => reg j (Finset.mem_insert_of_mem hj)
    have oldClip : IsRegion (closure (interior S)) := ih old
    have closed : IsClosed S := isClosed_biInter fun j hj => region_isClosed (old j hj)
    have head := reg i (Finset.mem_insert_self i T)
    rw [Finset.set_biInter_insert]
    change IsRegion (closure (interior (R i ∩ S)))
    simpa only [interior_inter, interior_of_clipped closed] using clip_region head oldClip

/-- The union of two finite regions is a finite region. -/
theorem region_union {P Q : Region} (p : IsRegion P) (q : IsRegion Q) :
    IsRegion (P ∪ Q) := by
  obtain ⟨n, R, properR, rfl⟩ := p
  obtain ⟨m, S, properS, rfl⟩ := q
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  let box (i : Fin (n + m)) := Sum.elim R S (e i)
  refine ⟨n+m, box, ?_, ?_⟩
  · intro i
    cases h : e i with
    | inl j => simpa only [box, h, Sum.elim_inl] using properR j
    | inr j => simpa only [box, h, Sum.elim_inr] using properS j
  · ext x
    constructor
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨e.symm (.inl i), by simp [box, hi]⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨e.symm (.inr i), by simp [box, hi]⟩
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      cases h : e i with
      | inl j => exact Or.inl (Set.mem_iUnion.mpr ⟨j, by simpa only [box, h, Sum.elim_inl] using hi⟩)
      | inr j => exact Or.inr (Set.mem_iUnion.mpr ⟨j, by simpa only [box, h, Sum.elim_inr] using hi⟩)

end Lax610153Proofs
