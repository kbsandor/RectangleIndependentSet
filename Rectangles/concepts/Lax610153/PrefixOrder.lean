import Lax610153.StripFamily

/-!
---
title: The sweep coordinate on a cyclic strip
type: definition
---
Compare whole blocks by position. Within a moving block pull each
parameter back to the first interval of the opened path. A fixed
point forms its own block. No enumeration of the blocks is needed.
-/
namespace Lax610153.PrefixOrder
open Lax610153.CyclicStrip Lax610153.Returns Lax610153.Bands Lax610153.TimeRanges
variable {s : ℕ}

noncomputable def offset (C : Cycle s) (x : ℝ) :=
  ((C.num x - (C.shift.val : ℤ)) % (s : ℤ)).toNat

noncomputable def anchor (C : Cycle s) (x : ℝ) :=
  (C.h.symm : ℝ → ℝ)^[offset C x] x

def cluster (C : Cycle s) (z : ℝ) := block C.h C.num s C.shift z

def upto (C : Cycle s) (z : ℝ) :=
  {x | x < z ∧ x ∉ cluster C z} ∪ {x ∈ cluster C z | anchor C x ≤ anchor C z}

def reading (C : Cycle s) (z : ℝ) (a : Tick) :=
  occupies C (part C (upto C z)) a

end Lax610153.PrefixOrder
