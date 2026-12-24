import Lax610153.AxisWindows

/-!
---
title: Bad windows of comparable shells
type: definition
---
The bit v describes the perpendicular representative, so true
corresponds to horizontal test lines. Each window is a set of shell
indices. Its order is induced by the lower endpoints along the line.
-/
noncomputable section
namespace Lax610153.ShellWindows
open Lax610153.Definitions Lax610153.Ranking Lax610153.AxisWindows
open scoped Classical

variable {n : ℕ}

def perAxis (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ) (v : Bool) : Finset (Family n) :=
  if v then windows V (fun i => (Q i).x.lo) (fun i => (Q i).y.lo) (fun i => (Q i).y.hi) t
  else windows V (fun i => (Q i).y.lo) (fun i => (Q i).x.lo) (fun i => (Q i).x.hi) t

def bad (v : Bool) (b : Fin n → Bool) (W : Family n) :=
  4 * (W.filter fun i => b i = v).card < W.card

def affected (A : Finset (Family n)) (v : Bool) (b : Fin n → Bool) : Family n :=
  (A.filter (bad v b)).biUnion id

def exceptional (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ)
    (k : Fin n → ℤ) (b : Fin n → Bool) : Family n :=
  (V.image k).biUnion fun j =>
    Finset.univ.biUnion fun v =>
      affected (perAxis Q (V.filter fun i => k i = j) t v) v b

end Lax610153.ShellWindows
