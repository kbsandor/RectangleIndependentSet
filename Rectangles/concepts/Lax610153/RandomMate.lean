import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
---
title: End choices in strip contraction
type: definition
---
An index represents a pending pair after returns have been treated.
Both incident strips choose one Boolean end. The proof
`Lax610153Proofs.random_mate` finds a single assignment joining at
least one quarter of the pairs by double counting. Three rounds
halve the pending count. These are local contraction facts.
-/
namespace Lax610153.RandomMate

structure Pair (β : Type) where
  left : β
  right : β
  leftEnd : Bool
  rightEnd : Bool
  distinct : left ≠ right

variable {β : Type}

def hit (p : Pair β) (f : β → Bool) : Prop :=
  f p.left = p.leftEnd ∧ f p.right = p.rightEnd

instance (p : Pair β) (f : β → Bool) : Decidable (hit p f) := by
  unfold hit
  infer_instance

def rounds (m : ℕ) : ℕ := 3 * Nat.clog 2 m

/-- A bound on the number left after the return and mate steps together. -/
def Contracts (pending : ℕ → ℕ) : Prop :=
  ∀ i, 4 * pending (i+1) ≤ 3 * pending i

end Lax610153.RandomMate
