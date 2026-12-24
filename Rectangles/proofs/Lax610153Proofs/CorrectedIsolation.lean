import Lax610153Proofs.EventOrder
import Lax610153Proofs.PrefixBoxes
import Lax610153Proofs.CorrectionCost
import Lax610153Proofs.NestedIsolation

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Spines Lax610153.SweepCharges Lax610153.SegmentTrees
variable {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι} {P : Region}

/-- Correct a finite nested family simultaneously. Only boxes around
exceptions can affect the count. Each cut receives the same fixed
neighborhoods, so monotonicity survives all corrections. -/
theorem isolation_from_order (input : Free S V B) (reg : IsRegion P)
    (inside : ∀ a ∈ V, points (S a) ⊆ interior P)
    (R : ι → Region) (T : ι → Finset ι) {u e : ℕ}
    (ok : ∀ a ∈ V, IsRegion (R a) ∧ R a ⊆ P ∧ sides (R a) ≤ u)
    (mem : ∀ a ∈ V, T a ⊆ V ∧ a ∈ T a)
    (chain : ∀ a ∈ V, ∀ b ∈ V,
      (T a ⊆ T b ∧ R a ⊆ R b) ∨ (T b ⊆ T a ∧ R b ⊆ R a))
    (separate : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → b ∉ T a ∨ a ∉ T b)
    (bad : ∀ a ∈ V, ∃ E : Finset ι, E.card ≤ e ∧ ∀ b ∈ V, b ∉ E →
      (b ∈ T a → points (S b) ⊆ interior (R a)) ∧
      (b ∉ T a → Disjoint (points (S b)) (R a))) :
    isolates S V P (192*(sides P + 2*(u + 8*e)^2 + 1)^2) := by
  obtain ⟨H,apart,boxes⟩ := segment_boxes_for_prefixes input (fun _ => interior P)
    (fun _ _ => isOpen_interior) inside V R (fun i hi => region_isClosed (ok i hi).1)
  let C (a : ι) := corrected V (fun i => boxSet (H i)) (R a) (T a)
  have test (a) (ha : a ∈ V) (b) (hb : b ∈ V) :
      (b ∈ T a → points (S b) ⊆ interior (C a)) ∧
      (b ∉ T a → Disjoint (points (S b)) (C a)) := by
    have sub := (boxes b hb).2.1
    exact ⟨fun yes => sub.trans (interior_mono (entered_subset_corrected (H := fun i => boxSet (H i)) (V := V) (B := R a) yes)),
      fun no => (later_interior_disjoint_corrected (mem a ha).1 apart
        (Finset.mem_sdiff.mpr ⟨hb,no⟩)).mono_left sub⟩
  have negative (a) (ha : a ∈ V) (b) (hb : b ∈ V) (no : b ∉ T a) :
      ¬ points (S b) ⊆ interior (C a) := by
    obtain ⟨x,hx⟩ := segment_nonempty (S b)
    exact fun yes => Set.disjoint_left.mp ((test a ha b hb).2 no) hx (interior_subset (yes hx))
  refine nested_isolation reg (Nat.le_add_right _ _) inside (V.image C) ?_ ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨E,num,clean⟩ := bad a ha
    have unchanged (b) (hb : b ∈ V) (he : b ∉ E) :
        (b ∈ T a → boxSet (H b) ⊆ R a) ∧ (b ∉ T a → Disjoint (boxSet (H b)) (R a)) := by
      have kept := (boxes b hb).2.2.2 a ha
      exact ⟨fun yes => (kept.1 ((clean b hb he).1 yes)).trans interior_subset,
        fun no => kept.2 ((clean b hb he).2 no)⟩
    obtain ⟨region,count⟩ := correction_cost (ok a ha).1 (mem a ha).1
      (fun b hb => (boxes b hb).1) apart unchanged
    refine ⟨region,corrected_subset_entry (region_isClosed reg) (ok a ha).2.1
      (fun b hb => (boxes b ((mem a ha).1 hb)).2.2.1.trans interior_subset),?_⟩
    exact count.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.add_le_add (ok a ha).2.2 (Nat.mul_le_mul_left 8 num)) 2)).trans (Nat.le_add_left _ _))
  · intro Q hQ U hU
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hU
    exact (chain a ha b hb).imp (fun h => corrected_mono h.2 h.1) (fun h => corrected_mono h.2 h.1)
  · intro b hb Q hQ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hQ
    exact (Classical.em (b ∈ T a)).imp (test a ha b hb).1 (test a ha b hb).2
  intro a ha b hb ne
  rcases separate a ha b hb ne with no | no
  · exact ⟨C a,Finset.mem_image_of_mem _ ha,
      fun iff => negative a ha b hb no (iff.mp ((test a ha a ha).1 (mem a ha).2))⟩
  exact ⟨C b,Finset.mem_image_of_mem _ hb,
    fun iff => negative b hb a ha no (iff.mpr ((test b hb b hb).1 (mem b hb).2))⟩

end Lax610153Proofs
