import Lax610153.CodeLength
import Lax610153.Ranking

/-!
---
title: Coordinates and input weights in binary
type: definition
---
A rational uses a sign bit and the binary magnitudes of its reduced
numerator and denominator. Each box has four ordered fields.
-/
namespace Lax610153.Records
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Ranking

def ratFields (x : ℚ) := (decide (x.num < 0), Bin.mk x.num.natAbs, Bin.mk x.den)
instance : Data ℚ := ⟨fun q => Rep (ratFields q)⟩
instance : Width ℚ := ⟨fun q => len (ratFields q)⟩

def boxFields {A : Type} (R : Box A) := (R.x.lo, R.x.hi, R.y.lo, R.y.hi)
instance {A : Type} [Data A] : Data (Box A) := ⟨fun R => Rep (boxFields R)⟩
instance {A : Type} [Width A] : Width (Box A) := ⟨fun R => len (boxFields R)⟩

end Lax610153.Records

namespace Lax610153.Records
open Lax610153.Computing Lax610153.CodeLength Lax610153.Ranking

def keyFields (k : Key) := ((ofLex k).1,ofLex (ofLex k).2)
instance : Data Key := ⟨fun k => Rep (keyFields k)⟩
instance : Width Key := ⟨fun k => len (keyFields k)⟩

end Lax610153.Records
