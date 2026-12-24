import Lax610153.StripPolicy
import Lax610153.BandMaps

/-!
---
title: Bounds for the path part of an update
type: definition
---
These counts separate the local cost of the time partitions from
the ambient size of the finite alphabet. Rows are counted with
their strip and index, and then summed across versions.
-/
namespace Lax610153.StripBounds
open Lax610153.Groups Lax610153.Strips Lax610153.Versions Lax610153.Predecessor
open Lax610153.Walks Lax610153.Bands

variable {B : Cell} {m s : ℕ} {A : Source B}

def available (r : Record A m s) :=
  ∀ v n x y, 0 < n → journey (r.U v) n x y → r.X v x n

noncomputable def rowsOf (V : Fin m → Set Strip) :=
  ∑ v, (locations (V v)).ncard

def stored (r : Record A m s) (V : Fin m → Set Strip) :=
  available r ∧ ∀ v, Tiling (states r) (r.U v) (V v)

noncomputable def chartSize (r : Record A m s) (z : ℕ) :=
  24 * (z + 2 * r.D.ncard) + 6 * A.U.ncard

noncomputable def localSize (r : Record A m s) :=
  96 * r.D.ncard + 6 * A.U.ncard

noncomputable def symbolSize (r : Record A m s) (k z : ℕ) :=
  2 * (k + 2) * (chartSize r z + 2 * localSize r)

noncomputable def markSize (r : Record A m s) (k z b : ℕ) :=
  4 * (4*s*(k+1)+2) * (chartSize r z + chartSize r b + symbolSize r k z)

noncomputable def newSize (r : Record A m s) (pairs : ℕ) (V : Fin m → Set Strip) :=
  2 * (chartSize r (2 * pairs) + (24 * rowsOf V + 6 * A.U.ncard))

end Lax610153.StripBounds
