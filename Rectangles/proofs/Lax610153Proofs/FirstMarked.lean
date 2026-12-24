import Lax610153Proofs.EmptySource
import Lax610153Proofs.UpdateTheorem

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Rotate Lax610153.Groups
open Lax610153.Atlas Lax610153.Combs Lax610153.Transfer Lax610153.Subdivision Lax610153.Update

variable {ι : Type} {B : Cell} {S : ι → Segment} {d : ℕ}

private theorem first_marked_free_card [DecidableEq ι] {g : Rules ι} {q r : State ι}
    (path : Relation.ReflTransGen (Step S B g d) q r) : r.free.card ≤ q.free.card := by
  induction path with
  | refl => exact le_rfl
  | tail _ step ih =>
    have drop := step_decreases step
    omega

/-- The first threshold either leaves the empty drawing stopped or supplies
a geometric transfer to a drawing with a marked spine. -/
theorem first_marked [DecidableEq ι] {U : Finset ι} {A : Source B}
    (empty : A.D = ∅) (g : Rules ι) (hd : 0 < d) (input : Free S U B) :
    Stopped S B g d ⟨U, ∅⟩ ∨
    (∃ (r : State ι) (T : Source B),
      Relation.ReflTransGen (Step S B g d) ⟨U, ∅⟩ r ∧
      Recorded S B r T.D ∧ Stopped S B g d r ∧ A.D ⊆ T.D ∧ A.M ⊆ T.M ∧ T.M.Nonempty ∧
      Rod.bar '' (T.D \ T.M) = Rod.bar '' (A.D \ A.M) ∪ S '' ((U : Set ι) \ (r.free : Set ι)) ∧
      ∃ (N : Layout B) (G : Lax610153.Children.Family A N) (H : Entry → Set ℝ)
        (J L : Entry × Entry → Set ℝ), GeometricStep S r d G T H J L) := by
  have prev : Recorded S B ⟨U, ∅⟩ A.D := empty.symm ▸ record_initial input
  obtain ⟨r, D, M, path, keep, marks, h, stop, sp, teeth⟩ :=
    assigned_threshold g hd prev A.plan.spines
  by_cases marked : M.Nonempty
  · right
    obtain ⟨N, eD, eM⟩ := layout_of_marked A.plan.size h.diagram sp marked
    subst D M
    obtain ⟨G, T, H, J, L, step⟩ := geometric_transfer hd prev keep marks h stop teeth
    refine ⟨r, T, path, ?_, stop, ?_, ?_, ?_, ?_, N, G, H, J, L, step⟩
    · rw [step.next.drawing]
      exact h
    · rw [step.next.drawing]
      exact keep
    · rw [step.next.marks]
      exact marks
    · rw [step.next.marks]
      exact marked
    · rw [step.next.drawing, step.next.marks]
      exact teeth
  · left
    have noMarks : M = ∅ := Set.not_nonempty_iff_eq_empty.mp marked
    have noRods : D = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j, hj, _, _⟩ := sp.tooth i hi
      rw [noMarks] at hj
      exact hj
    have noneAssigned : S '' ((U : Set ι) \ (r.free : Set ι)) = ∅ := by
      simpa [empty, noRods] using teeth.symm
    have kept : U ⊆ r.free := by
      intro i hi
      by_contra missing
      have imageMem : S i ∈ S '' ((U : Set ι) \ (r.free : Set ι)) :=
        Set.mem_image_of_mem _ ⟨hi, missing⟩
      rw [noneAssigned] at imageMem
      exact imageMem
    have free : r.free = U := (Finset.eq_of_subset_of_card_le kept (first_marked_free_card path)).symm
    have combs : r.combs = ∅ := by
      simpa [drawing, noRods] using h.exactUnion.symm
    have state : r = ⟨U, ∅⟩ := by
      cases r with
      | mk rs rsCombs =>
        change rs = U at free
        change rsCombs = ∅ at combs
        rw [free, combs]
    exact state ▸ stop

end Lax610153Proofs
