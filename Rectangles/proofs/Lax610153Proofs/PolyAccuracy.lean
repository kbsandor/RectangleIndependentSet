import Lax610153Proofs.PolyRat
import Mathlib.Data.Rat.Floor

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

/-- Convert a unary count to its binary magnitude by successive increments. -/
theorem poly_nat_to_bin {I : Type} {c : Ctx I} {n : I → ℕ} (pn : Poly c n) :
    Poly c (fun i => Bin.mk (n i)) := by
  have cap := bd_add (bd_mul (bd_const c 4) (poly_nat_bound pn)) (bd_const c 1)
  refine poly_iter (fun _ j => Bin.mk j) pn (poly_bin_const c 0) ?_ ?_
  · obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans ?_ (he i)⟩
    have bound := bin_size_of_lt_pow (Nat.lt_two_pow_self (n := j))
    change size (binary j) ≤ 4*n i+1
    omega
  · intro J d r u _ _ _ old
    exact poly_bin_add old (poly_bin_const d 1)

private theorem inverse_ceil_le {ε : ℚ} (pos : 0 < ε) (j : ℕ) :
    ⌈1 / ε⌉₊ ≤ j ↔ ε.den ≤ j*ε.num.natAbs := by
  have numerator := Rat.num_nonneg.mpr pos.le
  have den : (0:ℚ) < ε.den := by exact_mod_cast ε.den_pos
  have absEq : (ε.num.natAbs:ℚ) = (ε.num:ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg numerator)
  have val : (j:ℚ)*ε = ((j:ℚ)*(ε.num.natAbs:ℚ))/(ε.den:ℚ) := by
    rw [absEq, mul_div_assoc, Rat.num_div_den]
  calc
    ⌈1 / ε⌉₊ ≤ j ↔ 1 / ε ≤ (j:ℚ) := Nat.ceil_le
    _ ↔ 1 ≤ (j:ℚ)*ε := div_le_iff₀ pos
    _ ↔ 1 ≤ ((j:ℚ)*(ε.num.natAbs:ℚ))/(ε.den:ℚ) := by rw [val]
    _ ↔ (ε.den:ℚ) ≤ (j:ℚ)*(ε.num.natAbs:ℚ) := by rw [le_div_iff₀ den, one_mul]
    _ ↔ ε.den ≤ j*ε.num.natAbs := by exact_mod_cast Iff.rfl

private def roundedState (ε : ℚ) (j : ℕ) : Bin × ℕ :=
  (Bin.mk (j+1), min (j+1) ⌈1/ε⌉₊)

/-- Find the first sufficient unary accuracy index up to the cap.
The loop retains the binary encoding of its current candidate. -/
theorem poly_rounded {I : Type} {c : Ctx I} {n : I → ℕ} {ε : I → ℚ}
    (pn : Poly c n) (pe : Poly c ε) (hp : ∀ i, 0 < ε i) :
    Poly c (fun i => min (n i+1) (max 1 ⌈1/ε i⌉₊)) := by
  let s (i : I) (j : ℕ) := roundedState (ε i) j
  have positive (i : I) : 1 ≤ ⌈1/ε i⌉₊ :=
    Nat.one_le_ceil_iff.mpr (div_pos zero_lt_one (hp i))
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair (poly_bin_const c 1) (poly_const c 1))
    intro i
    change (Bin.mk 1,1) = (Bin.mk 1,min 1 ⌈1/ε i⌉₊)
    rw [min_eq_left (positive i)]
  have cap := bd_add (bd_mul (bd_const c 6) (poly_nat_bound pn)) (bd_const c 9)
  have fits : ∃ e : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans ?_ (he i)⟩
    have binLen := bin_size_of_lt_pow (Nat.lt_two_pow_self (n := j+1))
    have val := min_le_left (j+1) (⌈1/ε i⌉₊)
    dsimp only [s, roundedState]
    rw [len_pair, len_bin, len_nat]
    omega
  have final : Poly c (fun i => s i (n i)) := by
    refine poly_iter s pn init fits ?_
    intro J d r u ext _ idx old
    have epsilon := poly_pull pe ext
    have candidate : Poly d (fun j => Bin.mk (u j+1)) := poly_fst old
    have product := poly_bin_mul candidate (poly_rat_num_abs epsilon)
    have enough := poly_bin_le (poly_rat_den epsilon) product
    have prev : Poly d (fun j => min (u j+1) ⌈1/ε (r j)⌉₊) := poly_snd old
    have next := poly_if enough prev (poly_next (poly_next idx))
    refine poly_congr (poly_pair (poly_bin_add candidate (poly_bin_const d 1)) next) ?_
    intro j
    dsimp only [s, roundedState]
    by_cases found : (ε (r j)).den ≤ (u j+1)*(ε (r j)).num.natAbs
    · have least := (inverse_ceil_le (hp (r j)) (u j+1)).mpr found
      rw [if_pos found, min_eq_right least, min_eq_right (least.trans (Nat.le_succ _))]
    · have later := mt (inverse_ceil_le (hp (r j)) (u j+1)).mp found
      rw [if_neg found, min_eq_left (by omega)]
  refine poly_congr (poly_snd final) (fun i => ?_)
  change min (n i+1) ⌈1/ε i⌉₊ = min (n i+1) (max 1 ⌈1/ε i⌉₊)
  rw [max_eq_right (positive i)]

end Lax610153Proofs
