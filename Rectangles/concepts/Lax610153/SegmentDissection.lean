import Lax610153.Lines
import Lax610153.SegmentTrees
import Mathlib.Data.Nat.Log

/-!
---
title: The segment dissection lemma
type: definition
---
The supports of parallel segments must differ. Endpoint coordinates
may coincide. All segments are closed and have positive length.
-/
namespace Lax610153.SegmentDissection
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Lines Lax610153.Regions Lax610153.SegmentTrees

structure Input {ι : Type} (S : ι → Segment) (V : Finset ι) (B : Box ℝ) : Prop where
  inside : ∀ i ∈ V, points (S i) ⊆ openBox B
  separate : (V : Set ι).PairwiseDisjoint fun i => points (S i)
  supports : (V : Set ι).Pairwise fun i j => ¬onLine (S i) (S j)

/-- A single constant works for all accuracy parameters, frames and inputs. -/
def SegmentDissectionLemma : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 < k →
    ∃ W : ℕ, W ≤ 2 ^ (C*k*Nat.log 2 k) ∧
      ∀ {ι : Type} (B : Box ℝ), proper B → ∀ (S : ι → Segment) (V : Finset ι),
        Input S V B → ∃ T ⊆ V, (1 - 1 / (k : ℚ)) * (V.card : ℚ) ≤ (T.card : ℚ) ∧
          isolates S T (boxSet B) W

end Lax610153.SegmentDissection
