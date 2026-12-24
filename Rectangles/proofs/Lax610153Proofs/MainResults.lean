import Lax610153Proofs.Bellman
import Lax610153Proofs.Compress
import Lax610153Proofs.Isolation
import Lax610153Proofs.Rounding

/-!
# Results for the finite dynamic program

Read Definitions, Regions and Dissection for the geometric terms.
The inputs to the program are the ranked conflict graph, the weights,
a boundary budget and a finite table of descriptions. The geometric
existence theorem is an explicit hypothesis only in the last results.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Dissection
open Lax610153.DynamicProgram Lax610153.Tabulation Lax263307.WeightedIndependentSet

variable {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
  (w : Fin n → ℚ) (W : ℕ) (D : Descriptions n)

/-- For either convention, even a poor table cannot introduce conflicts. -/
theorem soundness (hr : ∀ i, proper (R i)) : Independent a R (run D W (graph (rankBox a R)) w) := by
  rw [run_eq_answer]
  exact (independent_iff a R hr _).mpr (answer_sound _ _ _ _)

/-- The root solution dominates any subset isolated by one dissection. -/
theorem comparison (hr : ∀ i, proper (R i)) (hw : ∀ i, 0 ≤ w i)
    (enum : W ≤ n → Enumerates (rankBox a R) W (frame n) D)
    {S : Family n} (tree : Isolates (rankBox a R) W (frame n) S) :
    weight w S ≤ weight w (run D W (graph (rankBox a R)) w) := by
  rw [run_eq_answer, answer]
  split
  · exact (exhaustive_spec _ w).2 S (isolation_independent _ _ (rank_proper a R hr) tree).2
  · rename_i h
    have hc := (compare_dissection _ _ _ _ w (rank_proper a R hr) hw
      (enum (le_of_not_gt h)) tree (Set.Subset.refl _)).2
    rw [inside_frame _ _ (ranked_frame a R)] at hc
    exact hc

/-- The comparison family S ranges over all independent subsets of the
arbitrary input. In particular S may be optimal. -/
theorem approximation (hr : ∀ i, proper (R i)) (hw : ∀ i, 0 ≤ w i)
    (ε : ℚ) (he : 0 < ε)
    (enum : W ≤ n → Enumerates (rankBox a R) W (frame n) D)
    (geometry : W ≤ n → Structural (rankBox a R) W (frame n) w ε) :
    let I := run D W (graph (rankBox a R)) w
    Independent a R I ∧
      ∀ S : Family n, Independent a R S → (1 - ε) * weight w S ≤ weight w I := by
  rw [run_eq_answer]
  exact input_approximation W D w a R hr hw ε he.le enum geometry

/-- An exact finite table exists mathematically. Its minimum-cost
compression suffices. Finding it efficiently is a separate obligation. -/
theorem finite_approximation (hr : ∀ i, proper (R i)) (hw : ∀ i, 0 ≤ w i)
    (ε : ℚ) (he : 0 < ε)
    (geometry : W ≤ n → Structural (rankBox a R) W (frame n) w ε) :
    ∃ E, Enumerates (rankBox a R) W (frame n) E ∧
      let I := run (compress E) W (graph (rankBox a R)) w
      Independent a R I ∧
        ∀ S : Family n, Independent a R S → (1 - ε) * weight w S ≤ weight w I := by
  obtain ⟨E, enum⟩ := finite_descriptions (rankBox a R) W (frame n)
  refine ⟨E, enum, ?_⟩
  rw [run_compress]
  exact approximation a R w W E hr hw ε he (fun _ => enum) geometry

/-- Conditional guarantee for any positive real accuracy. The threshold
and budget are uniform in the input. This makes no running-time claim. -/
theorem conditional_guarantee (geometry : DissectionTheorem) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ ε : ℝ, 0 < ε →
      let k := max k₀ ⌈1 / ε⌉₊
      ∀ {m : ℕ} (touch : Bool) (A : Fin m → Box ℚ), (∀ i, proper (A i)) →
      ∀ v : Fin m → ℚ, (∀ i, 0 ≤ v i) → ∀ E : Descriptions m,
      (width k ≤ m → Enumerates (rankBox touch A) (width k) (frame m) E) →
      let I := run E (width k) (graph (rankBox touch A)) v
      Independent touch A I ∧ ∀ S : Family m, Independent touch A S →
        (1 - ε) * (weight v S : ℝ) ≤ (weight v I : ℝ) := by
  obtain ⟨k₀, pos, h⟩ := geometry
  refine ⟨k₀, pos, fun ε he => ?_⟩
  intro k m touch A hp v hv E enum
  exact real_guarantee ε k (rounded_accuracy k₀ pos ε he).2
    (h k (le_max_left _ _)) touch A hp v hv E enum

end Lax610153Proofs
