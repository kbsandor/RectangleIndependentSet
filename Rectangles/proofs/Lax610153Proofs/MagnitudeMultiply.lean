import Lax610153Proofs.BinAdd
import Lax610153Proofs.MagnitudeCount
import Lax610153Proofs.PolyIter

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

private def multiplyState (a b j : ℕ) : Bin × Bin × Bin :=
  (Bin.mk (b/2^j), Bin.mk (a*2^j), Bin.mk (a*(b%2^j)))

private theorem product_lt_power {a b p q : ℕ} (ha : a < 2^p) (hb : b ≤ 2^q) :
    a*b < 2^(p+q) := by
  calc
    a*b ≤ a*2^q := Nat.mul_le_mul_left _ hb
    _ < 2^p*2^q := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))
    _ = _ := (Nat.pow_add _ _ _).symm

private theorem multiply_bit (a b j : ℕ) :
    (if b/2^j%2 = 1 then a*(b%2^j)+a*2^j else a*(b%2^j)) = a*(b%2^(j+1)) := by
  rw [Nat.pow_succ, Nat.mod_mul]
  by_cases odd : b/2^j%2 = 1
  · simp [odd, Nat.mul_add]
  · have zero : b/2^j%2 = 0 := by omega
    simp [zero]

/-- The shift-and-add loop scans the second operand. Its accumulator
is the product of the first operand and the consumed low digits. -/
theorem poly_bin_mul {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => Bin.mk (a i*b i)) := by
  let da (i : I) := Nat.log 2 (a i)+1
  let db (i : I) := Nat.log 2 (b i)+1
  let s (i : I) (j : ℕ) := multiplyState (a i) (b i) j
  have hcount : Poly c da := poly_bin_count h
  have kcount : Poly c db := poly_bin_count k
  have start : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair k (poly_pair h (poly_bin_const c 0)))
    intro i
    simp [s, multiplyState, Nat.mod_one]
  have cap := bd_add (bd_mul (bd_const c 12)
    (bd_add (poly_nat_bound hcount) (poly_nat_bound kcount))) (bd_const c 5)
  have fits : ∃ e : ℕ, ∀ i j, j ≤ db i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e, fun i j reach => le_trans ?_ (he i)⟩
    have alo : a i < 2^(da i) := bin_lt_count (a i)
    have blo : b i < 2^(db i) := bin_lt_count (b i)
    have inputSmall := (Nat.div_le_self (b i) (2^j)).trans_lt blo
    have shifted := product_lt_power alo (Nat.pow_le_pow_right (by decide) reach)
    have spent : a i*(b i%2^j) < 2^(da i+db i) :=
      product_lt_power alo ((Nat.mod_le (b i) (2^j)).trans blo.le)
    have ib := bin_size_of_lt_pow inputSmall
    have sb := bin_size_of_lt_pow shifted
    have cb := bin_size_of_lt_pow spent
    dsimp only [s, multiplyState]
    rw [len_pair, len_pair, len_bin, len_bin, len_bin]
    omega
  have all : Poly c (fun i => s i (db i)) := by
    refine poly_iter s kcount start fits ?_
    intro J d r u _ _ _ prior
    have rest : Poly d (fun j => Bin.mk (b (r j)/2^(u j))) := poly_fst prior
    have shifted : Poly d (fun j => Bin.mk (a (r j)*2^(u j))) := poly_fst (poly_snd prior)
    have acc : Poly d (fun j => Bin.mk (a (r j)*(b (r j)%2^(u j)))) := poly_snd (poly_snd prior)
    have next := poly_if (poly_bin_bit rest) (poly_bin_add acc shifted) acc
    refine poly_congr (poly_pair (poly_bin_tail rest)
      (poly_pair (poly_bin_push shifted (poly_bool d false)) next)) ?_
    intro j
    dsimp only [s, multiplyState]
    simp only [if_false, Bool.false_eq_true, Nat.add_zero]
    have half : b (r j)/2^(u j+1) = b (r j)/2^u j/2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have twice : 2*(a (r j)*2^u j) = a (r j)*2^(u j+1) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [half, twice, ← multiply_bit (a (r j)) (b (r j)) (u j)]
    split <;> rfl
  refine poly_congr (poly_snd (poly_snd all)) ?_
  intro i
  have enough : b i < 2^(db i) := bin_lt_count (b i)
  simp only [s, multiplyState, Nat.mod_eq_of_lt enough]

end Lax610153Proofs
