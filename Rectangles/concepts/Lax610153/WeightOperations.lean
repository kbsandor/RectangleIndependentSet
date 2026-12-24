import Lax610153.Faster

/-!
---
title: Counting additions and comparisons of weight sums
type: definition
---
The exhaustive branch and each table entry scan a finite set of
candidates. Each comparison of two keys costs one comparison of weight
sums and one addition per index to form those sums from zero.
Index comparisons used for ordering and breaking ties do not touch
the weights. The first projection is proved equal to the original
selection by `Lax610153Proofs.weighted_search_eq`.
-/
namespace Lax610153.WeightOperations
open Lax610153.Definitions Lax610153.DynamicProgram Lax610153.Tabulation
open Lax610153.GridDescriptions Lax610153.Ranking

variable {n : ℕ}

/-- Determine the traversal order without inspecting any weights. -/
def order (F : Finset (Family n)) : List (Family n) :=
  ((F.image (fun X => X.sort (· ≤ ·))).sort (· ≤ ·)).map List.toFinset

def scan (w : Fin n → ℚ) : List (Family n) → Family n × ℕ
  | [] => (∅, 0)
  | [a] => (a, 0)
  | a :: b :: xs =>
    let r := scan w (b :: xs)
    (if key w r.1 < key w a then a else r.1, r.2 + r.1.card + a.card + 1)

variable (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

def candidates (T : Table n) (X : Family n) : Finset (Family n) :=
  let children := (generate D (states D).card W).filter (Admissible D W G X)
  X.image (fun i => {i}) ∪ children.image (fun C => C.biUnion (lookup T))

def fill (T : Table n) (X : Family n) : Family n × ℕ :=
  scan w (order (candidates D W G T X))

def layers : ℕ → Table n × ℕ
  | 0 => (∅, 0)
  | k+1 =>
    let prev := layers k
    let S := (states D).filter (fun X => X.card = k+1)
    let row := fill D W G w prev.1
    (prev.1 ∪ S.image (fun X => (X, (row X).1)), prev.2 + ∑ X ∈ S, (row X).2)

def search (a : Bool) (B : Fin n → Box ℚ) : Family n × ℕ :=
  let R := rankBox a B
  let H := graph R
  if n < W then
    scan w (order (Finset.univ.powerset.filter fun S : Family n => H.IsIndepSet S))
  else
    let D := enumerate R W
    let rows := layers D W H w (n-1)
    let root := fill D W H w rows.1 Finset.univ
    (root.1, rows.2 + root.2)

end Lax610153.WeightOperations
