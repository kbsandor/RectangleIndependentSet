import Lax610153.GridNetwork

/-!
---
title: Straight portions between fresh shell shortcuts
type: definition
---
Contract each fresh shell to a point. Ordinary points form singleton
classes. Each retained straight portion is a subsegment of a link
of the original middle walk. Interiors of different portions never
meet the same class, and an endpoint class has only one contact
on its incident portion.
-/
noncomputable section
namespace Lax610153.Shortcuts
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.LinkChains
open scoped Classical

variable {n : ℕ} (A : Family n) (Q : Fin n → Box ℝ)

def related (p q : Point) : Prop :=
  p = q ∨ ∃ i ∈ A, p ∈ boxSet (Q i) ∧ q ∈ boxSet (Q i)

def hull (S : Region) : Region := {p | ∃ q ∈ S, related A Q p q}

def tight (p q : Point) : Prop :=
  ¬related A Q p q ∧
  (∀ z ∈ Set.uIcc p q, related A Q p z → z = p) ∧
  (∀ z ∈ Set.uIcc p q, related A Q q z → z = q) ∧
  (∀ i ∈ A, p ∉ interior (boxSet (Q i)) ∧ q ∉ interior (boxSet (Q i)))

def sourceLink (l : ℕ) (x : ℕ → Point) (p q : Point) :=
  ∃ i < l, Set.uIcc p q ⊆ Set.uIcc (x i) (x (i+1))

/-- The set Z records the straight portions, before connecting their
ends on the perimeters of the shortcut shells. -/
inductive Runs (l : ℕ) (x : ℕ → Point) : ℕ → Point → Point → Region → Prop
  | last {p q : Point} (link : sourceLink l x p q) (ends : tight A Q p q) :
      Runs l x 1 p q (Set.uIcc p q)
  | step {p q r s : Point} {m : ℕ} {Z : Region}
      (link : sourceLink l x p q) (ends : tight A Q p q) (jump : related A Q q r)
      (rest : Runs l x m r s Z)
      (only : ∀ z ∈ Set.uIcc p q, ∀ w ∈ Z, related A Q z w → z = q ∧ w = r) :
      Runs l x (m+1) p s (Set.uIcc p q ∪ Z)

end Lax610153.Shortcuts
