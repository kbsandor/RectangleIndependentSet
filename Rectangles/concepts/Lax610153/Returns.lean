import Lax610153.Versions
import Lax610153.ReturnComponents

/-!
---
title: Moving intervals of a return
type: definition
---
On a fixed-point-free component choose one origin. Each interval
contains the end from which the map moves, including when the motion
is to the left. Fixed points are singleton blocks. The block index
uses integer division so negative times are handled as well.
-/
namespace Lax610153.Returns
abbrev component := Lax610153.ReturnComponents.component

structure Orbit (h : ℝ ≃o ℝ) (z : ℝ) (I : ℤ → Set ℝ) : Prop where
  intervals : ∀ i, (I i).Nonempty ∧ (I i).OrdConnected
  apart : ∀ i j, i ≠ j → Disjoint (I i) (I j)
  whole : ∀ x, x ∈ component h z ↔ ∃ i, x ∈ I i
  next : ∀ i, h '' I i = I (i+1)
  ends : ∃ f : ℤ → ℝ, f 0 = z ∧ (∀ i, f (i+1) = h (f i)) ∧
    ((StrictMono f ∧ ∀ i, I i = Set.Ico (f i) (f (i+1))) ∨
     (StrictAnti f ∧ ∀ i, I i = Set.Ioc (f (i+1)) (f i)))

structure Numbering (h : ℝ ≃o ℝ) (n : ℝ → ℤ) : Prop where
  next : ∀ x, h x ≠ x → n (h x) = n x + 1
  intervals : ∀ z, h z ≠ z → ∃ u ∈ component h z, ∃ I, Orbit h u I ∧
    ∀ x ∈ component h z, ∀ i, x ∈ I i ↔ n x = i

def block (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (s : ℕ) (r : Fin s) (x : ℝ) : Set ℝ :=
  if h x = x then {x} else
    {y ∈ component h x | (n y - r.val) / (s : ℤ) = (n x - r.val) / (s : ℤ)}

end Lax610153.Returns
