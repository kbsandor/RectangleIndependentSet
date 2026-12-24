import Lax610153Proofs.Batch
import Lax610153Proofs.CombInvariant

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Rotate Lax610153.Spines
open Lax610153.Combs Lax610153.Definitions Lax610153.Ranking

private theorem drawing_union_eq (D E : Set Rod) :
    drawing (D ∪ E) = drawing D ∪ drawing E := by
  ext p
  simp only [drawing, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨j, hj | hj, hp⟩
    · exact Or.inl ⟨j, hj, hp⟩
    · exact Or.inr ⟨j, hj, hp⟩
  · rintro (⟨j, hj, hp⟩ | ⟨j, hj, hp⟩)
    · exact ⟨j, Or.inl hj, hp⟩
    · exact ⟨j, Or.inr hj, hp⟩

private theorem drawing_batch_eq {ι : Type} (S : ι → Segment) (H : Finset ι)
    (n : ℕ) (s : Segment) :
    drawing (batch S H n s) = points s ∪ ⋃ i ∈ H, points (S i) := by
  ext p
  simp only [drawing, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj, hp⟩
    rcases Set.mem_insert_iff.mp hj with rfl | ⟨i, hi, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨i, hi, hp⟩
  · rintro (hp | ⟨i, hi, hp⟩)
    · exact ⟨⟨n, s⟩, Set.mem_insert _ _, hp⟩
    · exact ⟨⟨n, S i⟩, Set.mem_insert_of_mem _ ⟨i, hi, rfl⟩, hp⟩

private theorem fresh_separate_spine {ι : Type} {S : ι → Segment} {A : Finset ι}
    {B : Box ℝ} {O : Region} {D : Set Rod} {G : Choice} {l r y : ℝ} {i : Rod}
    (hs : Admissible S A B O G l r y) (fresh : Fresh D G) (hi : i ∈ D) :
    Separate i.bar (spine l r y hs.length_pos) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro a ha hb
    change a ∈ ({y} : Set ℝ) at hb
    rw [Set.mem_singleton_iff] at hb
    subst a
    exact hs.support (Or.inl ((fresh i hi).1 ha))
  · apply Set.disjoint_left.mpr
    intro a ha hb
    change a ∈ ({l, r} : Set ℝ) at hb
    have hmem := (fresh i hi).2 ha
    rcases Set.mem_insert_iff.mp hb with he | he
    · exact hs.left (Or.inl (he ▸ hmem))
    · rw [Set.mem_singleton_iff] at he
      exact hs.right (Or.inl (he ▸ hmem))

/-- The labelled drawing records a horizontal insertion and keeps its coordinates
    separate from all segments that are still free. -/
theorem record_insert {ι : Type} [DecidableEq ι] {S : ι → Segment} {B : Box ℝ}
    {q : State ι} {D : Set Rod} {G : Choice} {l r y : ℝ}
    (n : ℕ) (hn : ∀ i ∈ D, i.label ≠ n) (h : Recorded S B q D) (fresh : Fresh D G)
    (hs : Admissible S q.free B q.combs G l r y) :
    Recorded S B (insertComb S q l r y)
      (D ∪ batch S (crossings S q.free l r y) n (spine l r y hs.length_pos)) := by
  let H := crossings S q.free l r y
  let s := spine l r y hs.length_pos
  let E := batch S H n s
  have dE : Diagram B E := batch_diagram n h.valid hs
  have rodCases {j : Rod} (hj : j ∈ E) :
      j = ⟨n, s⟩ ∨ ∃ i ∈ H, Rod.mk n (S i) = j := Set.mem_insert_iff.mp hj
  have label {j : Rod} (hj : j ∈ E) : j.label = n := by
    rcases rodCases hj with rfl | ⟨_, _, rfl⟩ <;> rfl
  have differentLabels {i j : Rod} (hi : i ∈ D) (hj : j ∈ E) : i.label ≠ j.label := by
    rw [label hj]
    exact hn i hi
  have newDrawing : drawing E = addComb S H ∅ l r y := by
    rw [drawing_batch_eq]
    change trace l r y ∪ _ = (∅ ∪ trace l r y) ∪ _
    rw [Set.empty_union]
  have acrossSeparate {i j : Rod} (hi : i ∈ D) (hj : j ∈ E) : Separate i.bar j.bar := by
    rcases rodCases hj with rfl | ⟨a, ha, rfl⟩
    · exact fresh_separate_spine hs fresh hi
    · exact h.reserved i hi a (mem_crossings.mp ha).1
  have acrossApart {i j : Rod} (hi : i ∈ D) (hj : j ∈ E) :
      Disjoint (points i.bar) (points j.bar) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    have pOld : p ∈ drawing D := Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩
    have pNew : p ∈ drawing E := Set.mem_iUnion₂.mpr ⟨j, hj, hq⟩
    rw [h.exactUnion] at pOld
    rw [newDrawing] at pNew
    exact Set.disjoint_left.mp (comb_disjoint h.valid hs) pNew pOld
  refine ⟨insert_valid h.valid hs, ⟨h.diagram.finite.union dE.finite, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro j (hj | hj)
    · exact h.diagram.inside j hj
    · exact dE.inside j hj
  · rintro i (hi | hi) j (hj | hj) hne
    · exact h.diagram.generic i hi j hj hne
    · exact acrossSeparate hi hj
    · have hsep := acrossSeparate hj hi
      exact ⟨hsep.1.symm, hsep.2.symm⟩
    · exact dE.generic i hi j hj hne
  · rintro i (hi | hi) j (hj | hj) hne
    · exact h.diagram.apart i hi j hj hne
    · exact acrossApart hi hj
    · exact (acrossApart hj hi).symm
    · exact dE.apart i hi j hj hne
  · rintro i (hi | hi) j (hj | hj) he hd
    · exact h.diagram.base i hi j hj he hd
    · exact (differentLabels hi hj he).elim
    · exact (differentLabels hj hi he.symm).elim
    · exact dE.base i hi j hj he hd
  · rw [drawing_union_eq, h.exactUnion, drawing_batch_eq]
    change q.combs ∪ (trace l r y ∪ _) = (q.combs ∪ trace l r y) ∪ _
    rw [Set.union_assoc]
  · intro i hi t ht
    have htOld : t ∈ q.free := (Finset.mem_sdiff.mp ht).1
    rcases hi with hi | hi
    · exact h.reserved i hi t htOld
    · rcases rodCases hi with rfl | ⟨a, ha, rfl⟩
      · exact spine_separate hs htOld
      · have hne : a ≠ t := fun he => (Finset.mem_sdiff.mp ht).2 (he ▸ ha)
        have haOld := (mem_crossings.mp ha).1
        exact ⟨h.valid.input.distinctY haOld htOld hne,
          h.valid.input.distinctX haOld htOld hne⟩

end Lax610153Proofs
