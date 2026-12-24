import Lax610153.Dissection
import Lax610153.PlaneNet
import Mathlib.Data.Int.Interval

/-!
---
title: Executable enumeration of boundary descriptions
type: definition
---
After ranking, each unit gap contains n rational positions. Store
the signed change of the horizontal difference of cell occupancy
at each nonzero vertex. Its absolute value is the local number of
corner incidences. A rectangular prefix sum recovers a cell, even
with holes and point contacts. Only the proofs use real coordinates.
-/
namespace Lax610153.GridDescriptions
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.PlaneNet Lax610153.DynamicProgram

def scale (n : ℕ) : ℤ := (n:ℤ)+1
def lower (n : ℕ) : ℤ := -(scale n)
def upper (n : ℕ) : ℤ := (2*n:ℤ)*scale n
noncomputable def coord (n : ℕ) (i : ℤ) : ℝ := (i:ℝ) / (scale n:ℝ)

def block (a b : ℤ) : Finset ℤ :=
  (Finset.range (b+1-a).toNat).image fun j : ℕ => a+(j:ℤ)

def cells (n : ℕ) : Finset Site :=
  (block (lower n) (upper n-1)).product (block (lower n) (upper n-1))

def nodes (n : ℕ) : Finset Site :=
  (block (lower n) (upper n)).product (block (lower n) (upper n))

def bit (U : Finset Site) (p : Site) : ℤ := if p ∈ U then 1 else 0

def change (U : Finset Site) (p : Site) : ℤ :=
  (bit U p - bit U (west p)) - (bit U (south p) - bit U (west (south p)))

def count (n : ℕ) (U : Finset Site) : ℕ :=
  ∑ p ∈ nodes n, (change U p).natAbs

def halo (n : ℕ) (R : Box ℕ) : Finset Site :=
  (block ((R.x.lo:ℤ)*scale n-1) ((R.x.hi:ℤ)*scale n)).product
    (block ((R.y.lo:ℤ)*scale n-1) ((R.y.hi:ℤ)*scale n))

def contained {n : ℕ} (R : Fin n → Box ℕ) (U : Finset Site) : Family n :=
  Finset.univ.filter fun i => halo n (R i) ⊆ U

abbrev Code := Finset (Site × ℤ)

def alphabet (n : ℕ) : Code := (nodes n).product (block (-2:ℤ) 2)

def encode (n : ℕ) (U : Finset Site) : Code :=
  ((nodes n).filter fun p => change U p ≠ 0).image fun p => (p,change U p)

def decode (n : ℕ) (D : Code) : Finset Site :=
  (cells n).filter fun p => (∑ e ∈ D, if e.1 ≤ p then e.2 else 0) = 1

def codes (n : ℕ) : ℕ → Finset Code
  | 0 => {∅}
  | j+1 => insert ∅ ((alphabet n).biUnion fun e => (codes n j).image (insert e))

def describe {n : ℕ} (R : Fin n → Box ℕ) (D : Code) : Family n × ℕ :=
  let U := decode n D
  (contained R U, count n U)

def atCost {n : ℕ} (R : Fin n → Box ℕ) (j : ℕ) : Descriptions n :=
  ((codes n j).image (describe R)).filter fun e => e.1 ≠ ∅ ∧ e.2 = j

def enumerate {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ) : Descriptions n :=
  (Finset.range (W+1)).biUnion (atCost R)

end Lax610153.GridDescriptions
