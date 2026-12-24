import Lax610153.Extensions

/-!
---
title: Recording spine insertions
type: definition
---
Number each comb when it is drawn. A horizontal insertion adds its
spine and exactly the assigned segments with this number. Use the same
operation in exchanged axes for a vertical insertion.
-/

namespace Lax610153.Rotate
open Lax610153.Extensions Lax610153.Spines Lax610153.Combs

def flipRod (i : Rod) : Rod := ⟨i.label, turn i.bar⟩

def spine (l r y : ℝ) (h : l < r) : Segment := ⟨false, l, r, y, h⟩

def batch {ι : Type} (S : ι → Segment) (H : Finset ι) (n : ℕ) (s : Segment) : Set Rod :=
  insert ⟨n, s⟩ ((fun i => Rod.mk n (S i)) '' (H : Set ι))

/-- One marked spine for each label. Every other rod of that
label is an assigned perpendicular segment. -/
structure SpinesOf (D M : Set Rod) : Prop where
  sub : M ⊆ D
  labels : Set.InjOn Rod.label M
  tooth : ∀ i ∈ D, ∃ j ∈ M, i.label = j.label ∧
    (i = j ∨ i.bar.vertical ≠ j.bar.vertical)

/-- Previously marked spines are retained when extending a drawing. -/
def Keeps (D F : Set Rod) : Prop :=
  ∀ M, SpinesOf D M → ∃ N, M ⊆ N ∧ SpinesOf F N

end Lax610153.Rotate
