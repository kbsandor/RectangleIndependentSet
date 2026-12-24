import Lax610153.DynamicProgram

/-!
---
title: Evaluating the finite table
type: definition
---
Generate child families by subtracting each child's cost from the
remaining budget. The maximum number of distinct states bounds the depth
even when an arbitrary input table contains zero costs. Fill the table
once in increasing cardinality. The final query uses the entire input.
-/

namespace Lax610153.Tabulation
open Finset Lax610153.Definitions Lax610153.DynamicProgram

abbrev Table (n : ℕ) := Finset (Family n × Family n)

variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

/-- Keep the least description cost for each nonempty set. -/
def compress : Descriptions n := (states D).image fun X => (X, cost D X)

def generate : ℕ → ℕ → Finset (Finset (Family n))
  | 0, _ => {∅}
  | k+1, B => insert ∅ (((states D).filter (fun Y => cost D Y ≤ B)).biUnion fun Y =>
      (generate k (B - cost D Y)).image (fun C => insert Y C))

def lookup (T : Table n) (Y : Family n) : Family n :=
  (T.filter (fun p => p.1 = Y)).biUnion Prod.snd

def entry (T : Table n) (X : Family n) : Family n :=
  let children := (generate D (states D).card W).filter (Admissible D W G X)
  best w (X.image (fun i => {i}) ∪ children.image (fun C => C.biUnion (lookup T)))

def table : ℕ → Table n
  | 0 => ∅
  | k+1 =>
    let T := table k
    T ∪ ((states D).filter (fun X => X.card = k+1)).image
      (fun X => (X, entry D W G w T X))

/-- The executable entry point given finite descriptions. -/
def run : Family n :=
  if n < W then exhaustive G w else entry D W G w (table D W G w (n-1)) univ

end Lax610153.Tabulation
