import Lax610153Proofs.BinBits
import Lax610153Proofs.MagnitudeCount
import Lax610153Proofs.PolyIter

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

private def compareState (a b j : ℕ) : Bin × Bin × Bool :=
  (Bin.mk (a/2^j), Bin.mk (b/2^j), decide (a%2^j < b%2^j))

private theorem compare_bit (a b j : ℕ) :
    a%2^(j+1) < b%2^(j+1) ↔
      (¬ (a/2^j%2 = 1) ∧ b/2^j%2 = 1) ∨
        ((a/2^j%2 = 1 ↔ b/2^j%2 = 1) ∧ a%2^j < b%2^j) := by
  have pow : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  have left := Nat.mod_lt a pow
  have right := Nat.mod_lt b pow
  rw [Nat.pow_succ, Nat.mod_mul (x := a), Nat.mod_mul (x := b)]
  by_cases am : a/2^j%2 = 1 <;> by_cases bm : b/2^j%2 = 1
  · simp [am,bm]
  · have bzero : b/2^j%2 = 0 := by omega
    simp [am,bzero]
    omega
  · have azero : a/2^j%2 = 0 := by omega
    simp [azero,bm]
    omega
  · have azero : a/2^j%2 = 0 := by omega
    have bzero : b/2^j%2 = 0 := by omega
    simp [azero,bzero]

private theorem poly_compare_advance {I : Type} {c : Ctx I} {a b n o : I → ℕ}
    (ha : Poly c (fun i => Bin.mk (a i))) (hb : Poly c (fun i => Bin.mk (b i)))
    (count : Poly c n) (start : Poly c (fun i => compareState (a i) (b i) (o i))) :
    Poly c (fun i => compareState (a i) (b i) (o i+n i)) := by
  let s (i : I) (j : ℕ) := compareState (a i) (b i) (o i+j)
  have la := poly_nat_bound (poly_bin_count ha)
  have lb := poly_nat_bound (poly_bin_count hb)
  have cap := bd_add (bd_mul (bd_const c 4) (bd_add la lb)) (bd_const c 7)
  have fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k := by
    obtain ⟨k,hk⟩ := cap
    refine ⟨k, fun i j _ => le_trans ?_ (hk i)⟩
    have asmall := (Nat.div_le_self (a i) (2^(o i+j))).trans_lt (bin_lt_count (a i))
    have bsmall := (Nat.div_le_self (b i) (2^(o i+j))).trans_lt (bin_lt_count (b i))
    dsimp only [s, compareState]
    rw [len_pair, len_pair, len_bin, len_bin]
    have ab := bin_size_of_lt_pow asmall
    have bb := bin_size_of_lt_pow bsmall
    have flags := len_bool (decide (a i%2^(o i+j) < b i%2^(o i+j)))
    omega
  have initial : Poly c (fun i => s i 0) := poly_congr start (fun i => by simp [s])
  refine poly_iter s count initial fits ?_
  intro J d r u _ _ _ old
  let pos (j : J) := o (r j)+u j
  have left : Poly d (fun j => Bin.mk (a (r j)/2^(pos j))) := poly_fst old
  have right : Poly d (fun j => Bin.mk (b (r j)/2^(pos j))) := poly_fst (poly_snd old)
  have prior : Poly d (fun j => decide (a (r j)%2^(pos j) < b (r j)%2^(pos j))) :=
    poly_snd (poly_snd old)
  have lbit := poly_bin_bit left
  have rbit := poly_bin_bit right
  have flagPoly := poly_or (poly_and (poly_not lbit) rbit) (poly_and (poly_iff lbit rbit) prior)
  refine poly_congr (poly_pair (poly_bin_tail left) (poly_pair (poly_bin_tail right) flagPoly)) ?_
  intro j
  have flags : decide ((¬ (a (r j)/2^pos j%2=1) ∧ b (r j)/2^pos j%2=1) ∨
      ((a (r j)/2^pos j%2=1 ↔ b (r j)/2^pos j%2=1) ∧
        a (r j)%2^pos j < b (r j)%2^pos j)) =
      decide (a (r j)%2^(pos j+1) < b (r j)%2^(pos j+1)) := by
    rw [decide_eq_decide]
    exact (compare_bit _ _ _).symm
  have shift : o (r j)+(u j+1) = pos j+1 := by dsimp [pos]; omega
  dsimp only [s, compareState]
  rw [shift, ← flags]
  simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]

/-- Compare binary magnitudes by retaining the most significant comparison
seen so far while consuming digits from the least significant end. -/
theorem poly_bin_lt {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => decide (a i < b i)) := by
  let da (i : I) := Nat.log 2 (a i)+1
  let db (i : I) := Nat.log 2 (b i)+1
  have initial : Poly c (fun i => compareState (a i) (b i) 0) := by
    apply poly_congr (poly_pair h (poly_pair k (poly_bool c false)))
    intro i
    simp [compareState, Nat.mod_one]
  have first : Poly c (fun i => compareState (a i) (b i) (da i)) := by
    simpa only [Nat.zero_add] using poly_compare_advance h k (poly_bin_count h) initial
  have both : Poly c (fun i => compareState (a i) (b i) (da i+db i)) :=
    poly_compare_advance h k (poly_bin_count k) first
  refine poly_congr (poly_snd (poly_snd both)) ?_
  intro i
  have pa : a i < 2^(da i+db i) := (bin_lt_count (a i)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : da i ≤ da i+db i))
  have pb : b i < 2^(da i+db i) := (bin_lt_count (b i)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : db i ≤ da i+db i))
  simp only [compareState, Nat.mod_eq_of_lt pa, Nat.mod_eq_of_lt pb]

/-- Non-strict comparison is the negation of strict comparison with reversed operands. -/
theorem poly_bin_le {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => decide (a i ≤ b i)) := by
  simpa only [not_lt] using poly_not (poly_bin_lt k h)

end Lax610153Proofs
