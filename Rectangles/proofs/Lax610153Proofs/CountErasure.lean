import Lax610153.SearchCounts

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.GridDescriptions Lax610153.Tabulation Lax610153.SearchCounts
open Lax610153.Algorithm

private theorem codeTree_erase (n j : ℕ) : (codeTree n j).1 = codes n j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [codeTree, codes, ih]

private theorem tests_erase {n : ℕ} (R : Fin n → Box ℕ) (j : ℕ) :
    (tests R j).1 = atCost R j := by
  simp only [tests, atCost, codeTree_erase]

theorem listing_eq {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ) :
    (listing R W).1 = enumerate R W := by
  simp only [listing, enumerate, tests_erase]

private theorem childTree_erase {n : ℕ} (D : Descriptions n) (k B : ℕ) :
    (childTree D k B).1 = generate D k B := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih => simp only [childTree, generate, ih]

private theorem fill_erase {n : ℕ} (D : Descriptions n) (W : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℚ)
    (T : Table n) (X : Family n) :
    (fill D W G v T X).1 = entry D W G v T X := by
  simp only [fill, entry, childTree_erase]

private theorem layers_erase {n : ℕ} (D : Descriptions n) (W : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℚ) (k : ℕ) :
    (layers D W G v k).1 = table D W G v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [layers, table, fill_erase, ih]

/-- Erasing the work count recovers the executable rectangle algorithm. -/
theorem search_eq {n : ℕ} (v : Fin n → ℚ) (k : ℕ) (touch : Bool) (B : Fin n → Box ℚ) :
    (search v k touch B).1 = rectangles k touch B v := by
  unfold search rectangles run
  by_cases h : n < Lax610153.CappedWidth.cappedWidth n k
  · simp only [if_pos h]
  · simp only [if_neg h, listing_eq, layers_erase, fill_erase]

end Lax610153Proofs
