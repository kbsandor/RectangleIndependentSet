import Lax610153.Returns

/-!
---
title: Whole blocks of a return
type: definition
---
A retained coordinate has its entire block in the domain interval
and the image of that interval. On the moving part, a component and
an integer together name one half-open interval of the orbit.
-/
namespace Lax610153.Trimming
open Lax610153.Returns

variable {s : ℕ}

def whole (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (r : Fin s) (I : Set ℝ) : Set ℝ :=
  {x | block h n s r x ⊆ I ∩ h '' I}

def label (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (x : ℝ) := (component h x, n x)

def beforeAll (I : Set ℝ) : Set ℝ := {x | ∀ y ∈ I, x < y}
def afterAll (I : Set ℝ) : Set ℝ := {x | ∀ y ∈ I, y < x}

def partialBlocks (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (r : Fin s) (J side : Set ℝ) :=
  {x ∈ J | ∃ y ∈ block h n s r x, y ∈ side}

end Lax610153.Trimming
