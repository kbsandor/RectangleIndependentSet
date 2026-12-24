import Lax610153.Algorithm

/-!
---
title: Counting generator calls in the finite algorithm
type: definition
---
The first projection reconstructs the ordinary program. Count one
unit per recursive generator call, one per tested description and
one per exhaustive candidate. These counts concern the source-level
search trees before merging equal outputs. Finite-set operations,
arithmetic, storage and compilation have no specified machine cost.
-/
namespace Lax610153.SearchCounts
open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.GridDescriptions Lax610153.Tabulation Lax610153.CappedWidth

def codeTree (n : ℕ) : ℕ → Finset Code × ℕ
  | 0 => ({∅},1)
  | j+1 =>
    let prior := codeTree n j
    (insert ∅ ((alphabet n).biUnion fun e => prior.1.image (insert e)),
      1 + (alphabet n).card * prior.2)

variable {n : ℕ} (R : Fin n → Box ℕ) (D : Descriptions n) (W : ℕ)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℚ)

def tests (j : ℕ) : Descriptions n × ℕ :=
  let c := codeTree n j
  (((c.1.image (describe R)).filter fun e => e.1 ≠ ∅ ∧ e.2 = j),c.2+c.1.card)

def listing : Descriptions n × ℕ :=
  ((Finset.range (W+1)).biUnion (fun j => (tests R j).1),
    ∑ j ∈ Finset.range (W+1), (tests R j).2)

def childTree : ℕ → ℕ → Finset (Finset (Family n)) × ℕ
  | 0, _ => ({∅},1)
  | k+1, B =>
    let S := (states D).filter (fun Y => cost D Y ≤ B)
    let next := fun Y => childTree k (B-cost D Y)
    (insert ∅ (S.biUnion fun Y => (next Y).1.image (insert Y)),
      1 + ∑ Y ∈ S, (next Y).2)

def fill (T : Table n) (X : Family n) : Family n × ℕ :=
  let candidates := childTree D (states D).card W
  let children := candidates.1.filter (Admissible D W G X)
  (best v (X.image (fun i => {i}) ∪ children.image (fun C => C.biUnion (lookup T))),
    candidates.2)

def layers : ℕ → Table n × ℕ
  | 0 => (∅,0)
  | k+1 =>
    let prev := layers k
    let S := (states D).filter (fun X => X.card = k+1)
    let row := fill D W G v prev.1
    (prev.1 ∪ S.image (fun X => (X,(row X).1)),prev.2 + ∑ X ∈ S, (row X).2)

def search (k : ℕ) (touch : Bool) (B : Fin n → Box ℚ) : Family n × ℕ :=
  let boxes := rankBox touch B
  let budget := cappedWidth n k
  let H := graph boxes
  if n < budget then (exhaustive H v, (Finset.univ : Family n).powerset.card)
  else
    let listed := listing boxes budget
    let rows := layers listed.1 budget H v (n-1)
    let root := fill listed.1 budget H v rows.1 Finset.univ
    (root.1,listed.2 + rows.2 + root.2)

end Lax610153.SearchCounts
