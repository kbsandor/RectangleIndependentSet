import Lax610153.Versions
import Mathlib.Data.Nat.Log

/-!
---
title: Scales and boundary complexity for the faster dissection
type: definition
---
The parameters are those of Section 4, with segment loss 1/(64k).
The powers 17 and 130 are the segment and rectangle boundary budgets.
-/

namespace Lax610153.FastLift

def m (k : ℕ) : ℕ := 16 * (64 * k)

def s (k : ℕ) : ℕ := (m k)^2

def Z (k : ℕ) : ℕ := m k * s k * (Lax610153.Versions.base (s k)) ^ (m k)

def c (k : ℕ) : ℕ := (Z k)^32

def C (k : ℕ) : ℕ := (c k)^4

def groupSize (k : ℕ) : ℕ := (C k)^8

def H (k : ℕ) : ℕ := (groupSize k * Z k)^8

def gap (k : ℕ) : ℕ := 2 ^ Nat.clog 2 ((C k)^4 * H k)

def budget (k : ℕ) : ℕ := (gap k)^17

def width (k : ℕ) : ℕ := (gap k)^130

end Lax610153.FastLift
