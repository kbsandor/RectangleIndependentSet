import Lax610153Proofs.MarkBoundaries
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Lax610153Proofs
open Lax610153.Definitions
open scoped BigOperators

/-- Select cuts in every strip. The global charge counts each mark once
through its assigned strip. -/
theorem mark_aggregation {ι κ : Type} (M : Finset ι) (W : Finset κ)
    (assign : ι → κ) (x : ι → Point) (t : ι → ℝ) (F : κ → ℝ → Region)
    (lands : ∀ i ∈ M, assign i ∈ W)
    (nested : ∀ w ∈ W, ∀ a b, F w a ⊆ F w b ∨ F w b ⊆ F w a)
    (closed : ∀ w ∈ W, ∀ a, IsClosed (F w a))
    (front : ∀ i ∈ M, x i ∈ frontier (F (assign i) (t i)))
    {G : ℕ} (hG : 0 < G) :
    ∃ U : κ → Finset ℝ, G * (∑ w ∈ W, (U w).card) ≤ M.card ∧
      ∀ w ∈ W,
        (∀ u ∈ U w, ∃ i ∈ M, assign i = w ∧ t i = u) ∧
        ∀ T : Finset ι, T ⊆ M → (∀ i ∈ T, assign i = w) →
          (∀ u ∈ U w, (∀ i ∈ T, x i ∈ interior (F w u)) ∨ (∀ i ∈ T, x i ∉ F w u)) →
          T.card < G := by
  classical
  let marks (w : κ) := M.filter (fun i => assign i = w)
  have localSelection (w : κ) (hw : w ∈ W) :
      ∃ V : Finset ℝ, (∀ u ∈ V, ∃ i ∈ marks w, t i = u) ∧
        G * V.card ≤ (marks w).card ∧
        ∀ T : Finset ι, T ⊆ marks w →
          (∀ u ∈ V, (∀ i ∈ T, x i ∈ interior (F w u)) ∨ (∀ i ∈ T, x i ∉ F w u)) →
          T.card < G := by
    refine mark_boundaries (marks w) x t (F w) (nested w hw) (closed w hw) ?_ hG
    intro i hi
    obtain ⟨member, key⟩ := Finset.mem_filter.mp hi
    simpa only [key] using front i member
  let U (w : κ) := if hw : w ∈ W then Classical.choose (localSelection w hw) else ∅
  have chosen (w : κ) (hw : w ∈ W) :
      (∀ u ∈ U w, ∃ i ∈ marks w, t i = u) ∧ G * (U w).card ≤ (marks w).card ∧
        ∀ T : Finset ι, T ⊆ marks w →
          (∀ u ∈ U w, (∀ i ∈ T, x i ∈ interior (F w u)) ∨ (∀ i ∈ T, x i ∉ F w u)) →
          T.card < G := by
    simpa only [U, dif_pos hw] using Classical.choose_spec (localSelection w hw)
  refine ⟨U, ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.card_eq_sum_card_fiberwise lands]
    exact Finset.sum_le_sum (fun w hw => (chosen w hw).2.1)
  · intro w hw
    obtain ⟨support, _, gap⟩ := chosen w hw
    refine ⟨?_, fun T subset assigned sides => gap T (fun i hi => ?_) sides⟩
    · intro u hu
      obtain ⟨i, hi, event⟩ := support u hu
      obtain ⟨member, key⟩ := Finset.mem_filter.mp hi
      exact ⟨i, member, key, event⟩
    · exact Finset.mem_filter.mpr ⟨subset hi, assigned i hi⟩

end Lax610153Proofs
