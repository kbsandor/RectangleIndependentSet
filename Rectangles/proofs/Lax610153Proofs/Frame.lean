import Lax610153.Dissection
import Lax610153Proofs.Ranking
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions

theorem ranked_frame {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) :
    IsFrame (rankBox a R) (frame n) := by
  have pos : (-1 : ℝ) < 2 * n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · exact ⟨⟨⟨-1, 2 * n⟩, ⟨-1, 2 * n⟩⟩, ⟨pos, pos⟩, rfl⟩
  intro i
  have bound (p : Fin n → Interval ℚ) :
      ((rankAxis a p i).hi : ℝ) < 2 * n := by
    have e : (rankAxis a p i).hi < 2 * n := endpoint_bound a p (i, true)
    exact_mod_cast e
  have lower (x : ℕ) : (-1 : ℝ) < x := by linarith [Nat.cast_nonneg (α := ℝ) x]
  rw [frame, interior_prod_eq, interior_Icc]
  intro p hp
  exact ⟨⟨lt_of_lt_of_le (lower _) hp.1.1, lt_of_le_of_lt hp.1.2 (bound fun j => (R j).x)⟩,
         ⟨lt_of_lt_of_le (lower _) hp.2.1, lt_of_le_of_lt hp.2.2 (bound fun j => (R j).y)⟩⟩

end Lax610153Proofs
