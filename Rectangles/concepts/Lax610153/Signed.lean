import Lax610153.CodeLength
import Mathlib.Data.Int.Basic

/-!
---
title: Signed counters for the finite grid
type: definition
---
The grid algorithm uses a sign and a unary magnitude after ranking.
-/
namespace Lax610153.Signed

open Lax610153.Computing Lax610153.CodeLength

def signed (v : ℤ) : Bool × ℕ :=
  (decide (v < 0), v.natAbs)

instance : Data ℤ := ⟨fun v t => Rep (signed v) t⟩

instance : Width ℤ := ⟨fun v => len (signed v)⟩

end Lax610153.Signed
