import Lax610153.ReturnComponents
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
---
title: Finite intervals for a strip return
type: definition
---
Only components meeting the finite sample need a list of elementary
intervals. Each list is read from left to right, with the inverse clock
when the return moves to the left.
-/
namespace Lax610153.FiniteBlocks
open Lax610153.ReturnComponents
open scoped Classical

structure ElementaryIntervals (h : ℝ ≃o ℝ) (Z : Finset ℝ) (C : Set ℝ) where
  clock : ℝ ≃o ℝ
  direction : clock = h ∨ clock = h.symm
  start : ℝ
  size : ℕ
  positive : 0 < size
  endpoint : ℕ → ℝ
  first : endpoint 0 = start
  step : ∀ i, endpoint (i + 1) = clock (endpoint i)
  increasing : StrictMono endpoint
  samples : ∀ x ∈ Z, x ∈ C → ∃ i : Fin size, x ∈ Set.Ico (endpoint i.val) (endpoint (i.val + 1))
  contained : ∀ i : Fin size, Set.Ico (endpoint i.val) (endpoint (i.val + 1)) ⊆ C
  leftmost : IsLeast ((↑Z : Set ℝ) ∩ C) start
  lastAbove : ∀ x ∈ Z, x ∈ C → x < endpoint size

variable {h : ℝ ≃o ℝ} {Z : Finset ℝ} {C : Set ℝ}

def elementary (L : ElementaryIntervals h Z C) (i : Fin L.size) : Set ℝ :=
  Set.Ico (L.endpoint i.val) (L.endpoint (i.val + 1))

def blockIndex {b : ℕ} (r : Fin b) (i : ℕ) : ℤ :=
  ((i : ℤ) - (r.val : ℤ)) / (b : ℤ)

def movingBlock (L : ElementaryIntervals h Z C) {b : ℕ} (r : Fin b) (q : ℤ) : Set ℝ :=
  {x | ∃ i : Fin L.size, blockIndex r i.val = q ∧ x ∈ elementary L i}

/-- The loss certificate for a finite family of actual returns. -/
structure Cut {ι : Type} (h : ℝ ≃o ℝ) (Z : Finset ℝ)
    (A : Finset ι) (time : ι → ℝ) (b : ℕ) where
  lists : ∀ C : Set ℝ, (∃ x ∈ Z, h x ≠ x ∧ component h x = C) →
    ElementaryIntervals h Z C
  shift : Fin b
  drops : ι → Prop
  loss : b * (A.filter drops).card ≤ A.card
  test : ∀ a, a ∈ A →
    if h (time a) = time a then ¬drops a else
      let C := component h (time a)
      ∃ hc, let L := lists C hc
           ∃ i j : Fin L.size, time a ∈ elementary L i ∧
             h (time a) ∈ elementary L j ∧
             (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧
             (drops a ↔ blockIndex shift i.val ≠ blockIndex shift j.val)

variable {ι : Type} {A : Finset ι} {time : ι → ℝ} {b : ℕ}

/-- An elementary interval in one of the finite lists selected by the cut. -/
def cutElementary (cut : Cut h Z A time b) (K : Set ℝ) : Prop :=
  ∃ C hc, ∃ i : Fin (cut.lists C hc).size, K = elementary (cut.lists C hc) i

/-- The union of the blocks that lie entirely in the overlap of the
domain of the return and its image. -/
def storedCore (h : ℝ ≃o ℝ) (I : Set ℝ) (blockAt : ℝ → Set ℝ) : Set ℝ :=
  {x | blockAt x ⊆ I ∩ h '' I}

/-- One local strip return, with the stored interval and the restrictions
needed for actual retained pairs outside it. -/
structure ReturnFringe (cut : Cut h Z A time b) (I : Set ℝ) (endpoints : Finset ℝ) where
  blockAt : ℝ → Set ℝ
  selfMem : ∀ x, x ∈ blockAt x
  interval : ∀ x, (blockAt x).OrdConnected
  same : ∀ x y, y ∈ blockAt x → blockAt x = blockAt y
  fixed : ∀ x ∈ endpoints, h x = x → blockAt x = {x}
  moving : ∀ C hc q, ∀ x ∈ movingBlock (cut.lists C hc) cut.shift q,
    blockAt x = movingBlock (cut.lists C hc) cut.shift q
  coreInterval : (storedCore h I blockAt).OrdConnected
  coreSubset : storedCore h I blockAt ⊆ I ∩ h '' I
  stays : ∀ a ∈ A, ¬cut.drops a →
    (time a ∈ storedCore h I blockAt ↔ h (time a) ∈ storedCore h I blockAt)
  elementaryFringe : Set (Set ℝ)
  finiteFringe : elementaryFringe.Finite
  fringeSize : elementaryFringe.ncard ≤ 2*b + 4
  fringeElementary : ∀ K ∈ elementaryFringe, cutElementary cut K
  fringeCovers : ∀ x ∈ Z, x ∈ I ∪ h '' I → x ∉ storedCore h I blockAt →
    h x ≠ x ∧ ∃ K ∈ elementaryFringe, x ∈ K
  restrictions : Set (Set ℝ × Set ℝ)
  finiteRestrictions : restrictions.Finite
  restrictionCount : restrictions.ncard ≤ 2 * elementaryFringe.ncard
  restrictionShape : ∀ p ∈ restrictions, p.1 ∈ elementaryFringe ∧ p.2 ∈ elementaryFringe ∧
    p.1 ≠ p.2 ∧ (I ∩ p.1 ∩ h ⁻¹' p.2).OrdConnected
  coversActual : ∀ a ∈ A, ¬cut.drops a → time a ∈ I → time a ∉ storedCore h I blockAt →
    ∃ p ∈ restrictions, time a ∈ p.1 ∧ h (time a) ∈ p.2

end Lax610153.FiniteBlocks
