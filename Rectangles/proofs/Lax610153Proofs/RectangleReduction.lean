import Lax610153.CutConstant
import Lax610153Proofs.DiskRecursion
import Lax610153Proofs.MainResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.ShellWindows Lax610153.AxisWindows Lax610153.PreparedShells
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
variable {h : ShellFamily R V F Q} {w : Fin n → ℚ} {ρ : ℚ} {budget t : ℕ}
variable {k : Fin n → ℤ} {b : Fin n → Bool} {T E U : Family n} {s : Segment}

open Lax610153.DiskCuts Lax610153.Dissection
variable {P : Region} {X D : Family n} {W cap B r : ℕ}

open Lax610153.DynamicProgram Lax610153.Tabulation Lax263307.WeightedIndependentSet

theorem widen_rectangle_tree {a d : ℕ} (tree : Isolates R a P X) (larger : a ≤ d) :
    Isolates R d P X := by
  induction tree with
  | leaf P X disk cost small fit =>
      exact .leaf P X disk (cost.trans larger) small fit
  | split P J Y disk ne sub cover apart budget _ ih =>
      exact .split P J Y disk ne sub cover apart (budget.trans larger) ih

end Lax610153Proofs
