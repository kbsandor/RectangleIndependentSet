import Lax610153Proofs.GridBlocks

namespace Lax610153Proofs

open Lax610153.Ranking Lax610153.GridDescriptions

/-- Every set of at most `j` alphabet symbols occurs among the enumerated codes. -/
theorem codes_complete {n j : ℕ} {D : Code} (sub : D ⊆ alphabet n) (size : D.card ≤ j) :
    D ∈ codes n j := by
  induction j generalizing D with
  | zero =>
    have empty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    simp [empty, codes]
  | succ j ih =>
    rw [codes]
    by_cases empty : D = ∅
    · simp [empty]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have rem : (D.erase e).card ≤ j := by
      have count := Finset.card_erase_add_one he
      omega
    have smaller := ih (fun _ h => sub (Finset.mem_of_mem_erase h)) rem
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨e,sub he,Finset.mem_image.mpr ⟨D.erase e,smaller,Finset.insert_erase he⟩⟩)

/-- At each step the enumerator may add one alphabet symbol or output the empty code. -/
theorem codes_card (n j : ℕ) : (codes n j).card ≤ ((alphabet n).card + 1)^j := by
  induction j with
  | zero => simp [codes]
  | succ j ih =>
    let B := (alphabet n).card + 1
    let step := fun e => (codes n j).image (insert e)
    have union : ((alphabet n).biUnion step).card ≤ (alphabet n).card * B^j :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le.trans ih
    have pos : 1 ≤ B^j := by
      have : 0 < B := Nat.zero_lt_succ _
      exact Nat.succ_le_of_lt (pow_pos this _)
    change (insert ∅ ((alphabet n).biUnion step)).card ≤ B^(j+1)
    calc
      _ ≤ ((alphabet n).biUnion step).card + 1 := Finset.card_insert_le _ _
      _ ≤ (alphabet n).card * B^j + B^j := Nat.add_le_add union pos
      _ = B^(j+1) := by rw [pow_succ]; dsimp [B]; ring

private theorem node_axis_card (n : ℕ) :
    (block (lower n) (upper n)).card = 2*n^2+3*n+2 := by
  rw [block_eq, Int.card_Icc]
  have difference : upper n + 1 - lower n = ((2*n^2+3*n+2 : ℕ) : ℤ) := by
    simp only [upper, lower, scale, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [difference, Int.toNat_natCast]

/-- With at least two rectangles, there are at most `n^12` symbols
including the extra choice for stopping enumeration. -/
theorem alphabet_card (n : ℕ) (large : 2 ≤ n) : (alphabet n).card + 1 ≤ n^12 := by
  have short : (block (-2 : ℤ) 2).card = 5 := by
    rw [block_eq, Int.card_Icc]
    decide
  have side : 2*n^2+3*n+2 ≤ 4*n^2 := by
    have lin : 3*n+2 ≤ 4*n := by omega
    have quad : 4*n ≤ 2*n^2 := by
      calc
        4*n = (2*2)*n := by rfl
        _ ≤ (2*n)*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 large)
        _ = 2*n^2 := by ring
    omega
  have pos : 1 ≤ n^4 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have eight : 81 ≤ n^8 :=
    (by decide : 81 ≤ (2 : ℕ)^8).trans (Nat.pow_le_pow_left large _)
  have grids : (nodes n).card = (2*n^2+3*n+2)*(2*n^2+3*n+2) := by
    change ((block (lower n) (upper n)) ×ˢ (block (lower n) (upper n))).card = _
    rw [Finset.card_product, node_axis_card]
  change ((nodes n) ×ˢ (block (-2 : ℤ) 2)).card + 1 ≤ _
  rw [Finset.card_product, short, grids]
  calc
    _ ≤ (4*n^2)*(4*n^2)*5 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul side side)) _
    _ = 80*n^4 + 1 := by ring
    _ ≤ 80*n^4 + n^4 := Nat.add_le_add_left pos _
    _ = 81*n^4 := by ring
    _ ≤ n^8 * n^4 := Nat.mul_le_mul_right _ eight
    _ = n^12 := (pow_add n 8 4).symm

/-- Decoding and filtering at a prescribed cost cannot increase
the number of enumerated descriptions. -/
theorem cost_growth {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (j : ℕ) :
    (atCost R j).card ≤ n^(12*j) := by
  calc
    (atCost R j).card ≤ ((codes n j).image (describe R)).card := Finset.card_filter_le _ _
    _ ≤ (codes n j).card := Finset.card_image_le
    _ ≤ ((alphabet n).card + 1)^j := codes_card n j
    _ ≤ (n^12)^j := Nat.pow_le_pow_left (alphabet_card n large) _
    _ = n^(12*j) := (pow_mul n 12 j).symm

end Lax610153Proofs
