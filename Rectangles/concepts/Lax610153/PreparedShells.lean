import Lax610153.ShellWindows

/-!
---
title: Oriented shells and straight passages
type: definition
---
The positive-weight subfamily V is independent. The set T records
isolated representatives. E contains omitted indices and members of
bad windows. A run must cover the entire closed line section of each
shell it meets, and hit at most one isolated representative.
-/
noncomputable section
namespace Lax610153.PreparedShells
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees Lax610153.ShellWindows
open scoped Classical

variable {n : ℕ}

structure Prepared {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
    (h : ShellFamily R V F Q) (w : Fin n → ℚ) (ρ : ℚ) (budget t : ℕ)
    (k : Fin n → ℤ) (b : Fin n → Bool) (T E : Family n) : Prop where
  dyadic : ∀ i ∈ V, (2 : ℚ) ^ k i ≤ w i ∧ w i < (2 : ℚ) ^ (k i + 1)
  length : 8 ≤ t
  chosen : T ⊆ V
  tree : isolates (fun i => central (Q i) (h.size i) (b i)) T F budget
  kept : (1 - ρ) * (∑ i ∈ V, w i) ≤ ∑ i ∈ T, w i
  errors : E = (V \ T) ∪ exceptional Q V t k b
  sub : E ⊆ V
  loss : (∑ i ∈ E, w i) ≤ 2 * ρ * (∑ i ∈ V, w i)

structure Passage {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
    (h : ShellFamily R V F Q) (b : Fin n → Bool) (T U : Family n) (s : Segment) : Prop where
  sub : U ⊆ V
  meet : ∀ i ∈ V, i ∈ U ↔ (points s ∩ boxSet (Q i)).Nonempty
  span : ∀ i ∈ U, if s.vertical then s.lo ≤ (Q i).y.lo ∧ (Q i).y.hi ≤ s.hi
    else s.lo ≤ (Q i).x.lo ∧ (Q i).x.hi ≤ s.hi
  hits : (T.filter fun i => (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1

end Lax610153.PreparedShells
