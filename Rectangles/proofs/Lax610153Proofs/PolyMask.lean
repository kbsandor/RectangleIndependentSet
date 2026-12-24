import Lax610153.Mask
import Lax610153Proofs.MagnitudeCount
import Lax610153Proofs.BinBits
import Lax610153Proofs.SetRange

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.Mask

theorem binary_power_size {m n : ℕ} (h : m ≤ 2^n) :
    len (Bin.mk m) ≤ 4*(n+1)+1 := by
  rw [len_bin]
  have grow : (2:ℕ)^n < 2^(n+1) := by
    rw [Nat.pow_succ]
    have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
    omega
  exact bin_size_of_lt_pow (h.trans_lt grow)

/-- Produce the binary number `2^n` by appending one zero digit per unary step. -/
theorem poly_two_pow {I : Type} {c : Ctx I} {n : I → ℕ} (pn : Poly c n) :
    Poly c (fun i => Bin.mk (2^n i)) := by
  have cap := bd_add (bd_mul (bd_const c 4) (poly_nat_bound pn)) (bd_const c 5)
  refine poly_iter (fun _ j => Bin.mk (2^j)) pn (poly_bin_const c 1) ?_ ?_
  · obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans (binary_power_size le_rfl) (le_trans ?_ (he i))⟩
    change 4*(j+1)+1 ≤ 4*n i+5
    omega
  · intro J d r u _ _ _ old
    refine poly_congr (poly_bin_push old (poly_bool d false)) (fun j => ?_)
    simp [Nat.pow_succ, Nat.mul_comm]

/-- Every indexed subfamily is encoded by a mask below the exhaustive bound. -/
theorem mask_surjective {n : ℕ} (s : Family n) : ∃ m < 2^n, subset n m = s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,Nat.pow_pos (by decide),by simp [subset]⟩
  | insert a s _ ih =>
    obtain ⟨m,small,correct⟩ := ih
    refine ⟨2^a.val ||| m, ?_, ?_⟩
    · apply Nat.lt_pow_two_of_testBit
      intro i hi
      have above : a.val < i := a.isLt.trans_le hi
      have mSmall := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi)
      rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne above.ne, Nat.testBit_lt_two_pow mSmall]
      rfl
    · rw [← correct]
      ext i
      simp only [subset, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_insert]
      have indices : a.val = i.val ↔ i = a :=
        ⟨fun eq => Fin.ext eq.symm, fun eq => congrArg Fin.val eq.symm⟩
      rw [indices]

private def prefixMask (n m j : ℕ) : Family n :=
  Finset.univ.filter fun i => i.val < j ∧ m.testBit i.val = true

private def maskState (n m j : ℕ) : Bin × Family n :=
  (Bin.mk (m/2^j), prefixMask n m j)

private theorem maskStep {n m j : ℕ} (room : j < n) :
    (if m/2^j%2 = 1 then insert ⟨j,room⟩ (prefixMask n m j) else prefixMask n m j) =
      prefixMask n m (j+1) := by
  ext i
  by_cases bit : m/2^j%2 = 1
  · simp only [if_pos bit, prefixMask, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨lt,selected⟩)
      · exact ⟨Nat.lt_succ_self _, by simp [Nat.testBit_eq_decide_div_mod_eq,bit]⟩
      · exact ⟨lt.trans (Nat.lt_succ_self _),selected⟩
    · rintro ⟨lt,selected⟩
      by_cases eq : i.val = j
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr ⟨by omega,selected⟩
  · simp only [if_neg bit, prefixMask, Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · exact fun ⟨lt,selected⟩ => ⟨lt.trans (Nat.lt_succ_self _),selected⟩
    · rintro ⟨lt,selected⟩
      refine ⟨?_,selected⟩
      by_contra! above
      have eq : i.val = j := by omega
      have wrong : m.testBit j = true := eq ▸ selected
      simp [Nat.testBit_eq_decide_div_mod_eq,bit] at wrong

/-- Decode the low bits of a binary magnitude into indices of a fixed
universe, dropping each processed bit and inserting only new members. -/
theorem poly_mask {I : Type} {c : Ctx I} {n m : I → ℕ}
    (pn : Poly c n) (pm : Poly c (fun i => Bin.mk (m i))) :
    Poly c (fun i => subset (n i) (m i)) := by
  let s (i : I) (j : ℕ) := maskState (n i) (m i) j
  let digits (i : I) := Nat.log 2 (m i)+1
  have nBound := poly_nat_bound pn
  have digitsBound : Bdd c.base digits := poly_nat_bound (poly_bin_count pm)
  have tailBound := bd_add (bd_mul (bd_const c 4) digitsBound) (bd_const c 1)
  have setBound := bd_add (bd_const c 1)
    (bd_mul nBound (bd_add (bd_mul (bd_const c 2) nBound) (bd_const c 2)))
  have cap := bd_add (bd_add (bd_const c 1) tailBound) setBound
  have fits : ∃ e : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j _ => le_trans ?_ (he i)⟩
    have boundTail : len (Bin.mk (m i/2^j)) ≤ 4*digits i+1 :=
      bin_size_of_lt_pow ((Nat.div_le_self (m i) _).trans_lt (bin_lt_count (m i)))
    have setItems (a : Fin (n i)) (_ : a ∈ prefixMask (n i) (m i) j) : len a ≤ 2*n i+1 := by
      rw [len_fin]
      have := a.isLt
      omega
    have boundSet : len (prefixMask (n i) (m i) j) ≤ 1+n i*(2*n i+2) := by
      apply (len_set_bound setItems).trans
      have few : (prefixMask (n i) (m i) j).card ≤ n i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_left _ (by omega : 1+(2*n i+1) ≤ 2*n i+2) |>.trans
        (Nat.mul_le_mul_right _ few)
    dsimp only [s, maskState]
    rw [len_pair]
    exact Nat.add_le_add (Nat.add_le_add_left boundTail 1) boundSet
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair pm (poly_empty c (fun i => Fin (n i))))
    intro i
    simp [s, maskState, prefixMask]
  have result : Poly c (fun i => s i (n i)) := by
    refine poly_iter s pn init fits ?_
    intro J d r u _ room idx old
    let pick (j : J) : Fin (n (r j)) := ⟨u j,room j⟩
    have pickPoly : Poly d pick := poly_fin idx
    have tail : Poly d (fun j => Bin.mk (m (r j)/2^(u j))) := poly_fst old
    have chosen : Poly d (fun j => prefixMask (n (r j)) (m (r j)) (u j)) := poly_snd old
    have fresh (j : J) : pick j ∉ prefixMask (n (r j)) (m (r j)) (u j) := by
      simp [prefixMask,pick]
    have next := poly_if (poly_bin_bit tail) (poly_insert_new pickPoly chosen fresh) chosen
    refine poly_congr (poly_pair (poly_bin_tail tail) next) (fun j => ?_)
    dsimp only [s, maskState]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact congrArg (fun U => (Bin.mk (m (r j)/2^(u j+1)),U)) (maskStep (room j))
  refine poly_congr (poly_snd result) (fun i => ?_)
  ext a
  simp [s,maskState,prefixMask,subset]

end Lax610153Proofs
