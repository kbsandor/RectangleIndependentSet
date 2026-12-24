import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic

/-!
---
title: A local deletion rule on sweep itineraries
type: definition
---
Use integer indices for a portion of the directed itinerary that is long
enough for the indicated windows. Only the displayed finite radii matter.
The deletion test here is the forward test, before also deleting the
reverse traversal. A least priority qualifies even in case of a tie.
-/

namespace Lax610153.Words

variable {α : Type*} (σ : ℤ → α)

/-- A period of the word on the integer interval from -r to r. -/
def HasPeriod (r p : ℤ) : Prop :=
  ∀ t : ℤ, -r ≤ t → t + p ≤ r → σ t = σ (t + p)

def SameWord (r i j : ℤ) : Prop :=
  ∀ d ∈ Set.Icc (-r) r, σ (i + d) = σ (j + d)

/-- An endpoint of a window of distinct words attains its least priority. -/
def Marked (s : ℤ) (priority : ℤ → ℝ) (i : ℤ) : Prop :=
  ∃ a : ℤ, (i = a ∨ i = a + s) ∧
    (∀ x ∈ Set.Icc a (a + s), ∀ y ∈ Set.Icc a (a + s),
      x < y → ¬ SameWord σ (3*s) x y) ∧
    ∀ j ∈ Set.Icc a (a + s), priority i ≤ priority j

end Lax610153.Words
