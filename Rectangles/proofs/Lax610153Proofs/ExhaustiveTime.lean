import Lax610153Proofs.PolyLoop
import Lax610153Proofs.PolyCompatCore
import Lax610153Proofs.PolyBest
import Lax610153Proofs.PolyMask
import Lax610153Proofs.BinAdd
import Lax610153Proofs.MagnitudeCompare

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram Lax610153.Tabulation
open Lax610153.Mask Lax263307.WeightedIndependentSet

private def searched {n : ℕ} (R : Fin n → Box ℕ) (j : ℕ) : Finset (Family n) :=
  insert ∅ (((Finset.range j).image (subset n)).filter fun S => (graph R).IsIndepSet S)

private def searchState {n : ℕ} (R : Fin n → Box ℕ) (w : Fin n → ℚ) (j : ℕ) :
    Bin × Family n :=
  (Bin.mk j, best w (searched R j))

private theorem search_next {n : ℕ} (R : Fin n → Box ℕ) (w : Fin n → ℚ) (j : ℕ) :
    best w (searched R (j+1)) =
      if (graph R).IsIndepSet (subset n j) ∧ key w (best w (searched R j)) < key w (subset n j)
      then subset n j else best w (searched R j) := by
  by_cases keep : (graph R).IsIndepSet (subset n j)
  · have extend : searched R (j+1) = insert (subset n j) (searched R j) := by
      simp [searched, Finset.range_add_one, Finset.filter_insert, keep, Finset.insert_comm]
    have nonempty : (searched R j).Nonempty := Finset.insert_nonempty _ _
    rw [extend, best_insert_nonempty w nonempty (subset n j)]
    simp [keep]
  · have unchanged : searched R (j+1) = searched R j := by
      simp [searched, Finset.range_add_one, Finset.filter_insert, keep]
    simp [unchanged, keep]

private theorem search_full {n : ℕ} (R : Fin n → Box ℕ) :
    searched R (2^n) = (Finset.univ : Family n).powerset.filter fun S : Family n => (graph R).IsIndepSet S := by
  have all : (Finset.range (2^n)).image (subset n) = (Finset.univ : Finset (Family n)) := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨m,small,eq⟩ := mask_surjective a
    exact Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr small,eq⟩
  have powerset : (Finset.univ : Family n).powerset = (Finset.univ : Finset (Family n)) := by
    ext a
    simp
  have empty : (graph R).IsIndepSet (∅ : Family n) := by
    simp [SimpleGraph.IsIndepSet]
  rw [searched, all, powerset]
  exact Finset.insert_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩)

/-- Visit one bounded-width binary mask per iteration and retain only the
best independent subfamily encountered, using the exact exhaustive tie rule. -/
theorem exhaustive_time {I : Type} {c : Ctx I} {n : I → ℕ}
    {R : ∀ i, Fin (n i) → Box ℕ} {w : ∀ i, Fin (n i) → ℚ}
    (pn : Poly c n) (pr : Access c R)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Scaled c (fun i => 2 ^ n i) (fun i => exhaustive (graph (R i)) (w i)) := by
  let s (i : I) (j : ℕ) := searchState (R i) (w i) j
  let count (i : I) := 2 ^ n i
  have positive (i : I) : 0 < count i := Nat.pow_pos (by decide)
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair (poly_bin_const c 0) (poly_empty c (fun i => Fin (n i))))
    intro i
    simp [s, searchState, searched, best_singleton]
  have nBound := poly_nat_bound pn
  have idxBound := bd_add (bd_mul (bd_const c 4) nBound) (bd_const c 5)
  have setBound := bd_add (bd_const c 1)
    (bd_mul nBound (bd_add (bd_mul (bd_const c 2) nBound) (bd_const c 2)))
  have allBounds := bd_add (bd_add (bd_const c 1) idxBound) setBound
  have fits : ∃ k : ℕ, ∀ i j, j ≤ count i → len (s i j) ≤ c.base i ^ k := by
    obtain ⟨k, hk⟩ := allBounds
    refine ⟨k, fun i j room => le_trans ?_ (hk i)⟩
    let B := best (w i) (searched (R i) j)
    have items (a : Fin (n i)) (_ : a ∈ B) : len a ≤ 2*n i+1 := by
      rw [len_fin]
      have := a.isLt
      omega
    have few : B.card ≤ n i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have bBound : len B ≤ 1+n i*(2*n i+2) := by
      apply (len_set_bound items).trans
      rw [show 1+(2*n i+1) = 2*n i+2 by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ few) 1
    have counter : len (Bin.mk j) ≤ 4*n i+5 := (binary_power_size room).trans (by omega)
    change len (Bin.mk j,B) ≤ (1+(4*n i+5))+(1+n i*(2*n i+2))
    rw [len_pair]
    exact Nat.add_le_add (Nat.add_le_add_left counter 1) bBound
  have run : Scaled c count (fun i => s i (count i)) := by
    refine scaled_loop s count init positive fits ?_
    intro J d r u ext room old
    have counter : Poly d (fun j => Bin.mk (u j)) := poly_fst old
    have past : Poly d (fun j => best (w (r j)) (searched (R (r j)) (u j))) := poly_snd old
    have candidate := poly_mask (poly_pull pn ext) counter
    have isIndep := poly_independent (R := fun j => R (r j)) (access_pull (f := R) pr ext) candidate
    have better := poly_key_lt (w := fun j => w (r j)) past candidate
      (fun e p q => cmp (ext_trans ext e) p q)
    have prefer := poly_and isIndep better
    have ahead := poly_pair (poly_bin_add counter (poly_bin_const d 1))
      (poly_if prefer candidate past)
    have limit := poly_two_pow (poly_pull pn ext)
    have guard : Poly d (fun j => decide (u j < count (r j))) := poly_bin_lt counter limit
    refine poly_congr (poly_pair guard (poly_if guard ahead old)) ?_
    intro j
    by_cases more : u j < count (r j)
    · rw [if_pos more, min_eq_left more]
      dsimp only [s, searchState]
      rw [search_next]
    · have stop : count (r j) ≤ u j+1 := Nat.le_succ_of_le (Nat.le_of_not_gt more)
      have atEnd : u j = count (r j) := (room j).antisymm (Nat.le_of_not_gt more)
      rw [if_neg more, min_eq_right stop, atEnd]
  have output := scaled_snd run positive
  have final : (fun i => (s i (count i)).2) = (fun i => exhaustive (graph (R i)) (w i)) := by
    funext i
    change best (w i) (searched (R i) (2^n i)) = exhaustive (graph (R i)) (w i)
    rw [search_full, exhaustive]
  exact final ▸ output

end Lax610153Proofs
