import Lax610153Proofs.Comparison
import Lax610153Proofs.Frame

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Dissection Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ) (F : Region)
  (D : Descriptions n) (w : Fin n → ℚ)

theorem answer_sound : (graph B).IsIndepSet (answer D W (graph B) w) := by
  unfold answer
  split
  · exact (exhaustive_spec (graph B) w).1
  · exact (solve_sound D W (graph B) w univ).2

/-- Only the branch using the table needs descriptions or geometry. -/
theorem ranked_approximation (hb : ∀ i, proper (B i)) (hw : ∀ i, 0 ≤ w i)
    (ε : ℚ) (he : 0 ≤ ε) (hf : IsFrame B F)
    (enum : W ≤ n → Enumerates B W F D) (geom : W ≤ n → Structural B W F w ε) :
    IsApproximation (graph B) w ε (answer D W (graph B) w) := by
  refine ⟨answer_sound B W D w, ?_⟩
  intro S hs
  unfold answer
  split
  · have hn : 0 ≤ weight w S := sum_nonneg fun i _ => hw i
    exact (mul_le_of_le_one_left hn (sub_le_self 1 he)).trans
      ((exhaustive_spec (graph B) w).2 S hs)
  · rename_i h
    obtain ⟨T, _, retained, tree⟩ := geom (le_of_not_gt h) S hs
    have hc := (compare_dissection B W F D w hb hw (enum (le_of_not_gt h)) tree
      (Set.Subset.refl _)).2
    rw [inside_frame B F hf] at hc
    exact retained.trans hc

/-- Undo the independent coordinate rankings on both axes. -/
theorem input_approximation (a : Bool) (R : Fin n → Box ℚ) (hr : ∀ i, proper (R i))
    (hw : ∀ i, 0 ≤ w i) (ε : ℚ) (he : 0 ≤ ε)
    (enum : W ≤ n → Enumerates (rankBox a R) W (frame n) D)
    (geom : W ≤ n → Structural (rankBox a R) W (frame n) w ε) :
    let I := answer D W (graph (rankBox a R)) w
    Independent a R I ∧
      ∀ S : Family n, Independent a R S → (1 - ε) * weight w S ≤ weight w I := by
  have h := ranked_approximation (rankBox a R) W (frame n) D w (rank_proper a R hr)
    hw ε he (ranked_frame a R) enum geom
  exact ⟨(independent_iff a R hr _).mpr h.1,
    fun S hs => h.2 S ((independent_iff a R hr S).mp hs)⟩

end Lax610153Proofs
