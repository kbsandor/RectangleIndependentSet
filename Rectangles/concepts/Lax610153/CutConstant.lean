import Lax610153.DiskCuts

/-!
---
title: The local partition bound at a specified coefficient
type: definition
---
This is the predicate under the existential binder in DiskCutBound.
Keeping its coefficient visible makes the accuracy threshold explicit.
-/
noncomputable section
namespace Lax610153.CutConstant
open Lax610153.DiskCuts
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.PreparedShells Lax610153.Dissection
open scoped Classical

def AtCoefficient (c : ℕ) : Prop :=
  ∀ {m : ℕ} {A : Fin m → Box ℕ} {S : Family m}
    {P : Region} {Z : Fin m → Box ℝ}, (∀ i, proper (A i)) → IsFrame A P →
    ∀ (h : ShellFamily A S P Z) (b : Fin m → Bool) (T : Family m), T ⊆ S →
      ∀ (k q : ℕ), 0 < k → isolates (fun i => central (Z i) (h.size i) (b i)) T P k →
        let B := c*k^4
        LocalCuts h b T B q (c*(B+q)^2)

end Lax610153.CutConstant
