import Lax610153Proofs.PolyCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing

theorem bin_lt_count (a : ℕ) : a < 2^(Nat.log 2 a+1) := by
  by_cases zero : a = 0
  · simp [zero]
  · rw [← Nat.log2_eq_log_two]
    exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)

theorem bin_size_of_lt_pow {a k : ℕ} (small : a < 2^k) :
    size (binary a) ≤ 4*k+1 := by
  by_cases zero : a = 0
  · subst a
    rw [binary]
    simp [size]
  · have count : Nat.log 2 a+1 ≤ k := by
      rw [← Nat.log2_eq_log_two]
      exact Nat.succ_le_of_lt ((Nat.log2_lt zero).mpr small)
    have bound := binary_size a
    omega

private def digits (a : ℕ) : ℕ := if a = 0 then 0 else Nat.log 2 a+1

private theorem digits_tail {a : ℕ} (pos : a ≠ 0) : digits a = digits (a/2)+1 := by
  by_cases next : a/2 = 0
  · have : a = 1 := by omega
    subst a
    decide
  · have more : 2 ≤ a := by omega
    rw [digits, if_neg pos, digits, if_neg next, Nat.log_of_one_lt_of_le (by decide : 1 < (2:ℕ)) more]

private theorem bin_step {a : ℕ} (pos : a ≠ 0) :
    binary a = .p (flag (decide (a%2=1))) (binary (a/2)) := by
  conv => lhs; rw [binary]
  simp [pos]

private theorem bin_leaf : binary 0 = .z := by rw [binary]; rfl

private def countBody : Prog :=
  .test .fst
    (.pair (.pair .zero .zero) (.pair (.comp .fst .snd) (.pair .zero .snd)))
    (.pair .zero .snd)

private def countProg : Prog :=
  .test .skip (.comp (.pair .skip .zero) (.loop countBody)) (.pair .zero .zero)

private theorem count_body_more (b r u : T) {B : ℕ}
    (fits : size (.p (.p b r) u) ≤ B) :
    ∃ t ≤ 40*B, Eval countBody (.p (.p b r) u) (.p (flag true) (.p r (.p .z u))) t := by
  let x := T.p (.p b r) u
  have guard := Eval.fst (.p b r) u
  have zero := Eval.zero x
  have yes := zero.pair zero
  have tail := guard.comp (Eval.snd b r)
  have succ := zero.pair (Eval.snd (.p b r) u)
  refine ⟨_, ?_, Eval.yes guard (yes.pair (tail.pair succ))⟩
  simp only [size, x] at fits ⊢
  omega

private theorem count_body_done (u : T) {B : ℕ} (fits : size (.p .z u) ≤ B) :
    ∃ t ≤ 40*B, Eval countBody (.p .z u) (.p .z u) t := by
  refine ⟨_, ?_, Eval.no (Eval.fst .z u) ((Eval.zero (.p .z u)).pair (Eval.snd .z u))⟩
  simp only [size] at fits ⊢
  omega

private theorem count_loop (a : ℕ) {B : ℕ} (acc : ℕ)
    (fits : size (.p (binary a) (unary acc)) ≤ B) :
    Eval (.loop countBody) (.p (binary a) (unary acc)) (unary (acc + digits a))
      (50*B*(size (binary a)+1)) := by
  induction a using Nat.strong_induction_on generalizing acc with
  | h a ih =>
    by_cases zero : a = 0
    · subst a
      rw [bin_leaf] at fits ⊢
      obtain ⟨t, ht, run⟩ := count_body_done (unary acc) fits
      change Eval (.loop countBody) (.p .z (unary acc)) (unary acc) (50*B*(size .z+1))
      have positive : 0 < B := by simp only [size] at fits; omega
      exact (Eval.stop run).weaken (by simp only [size]; omega)
    · let b := flag (decide (a%2=1))
      have split : binary a = .p b (binary (a/2)) := bin_step zero
      have rawFits : size (.p (.p b (binary (a/2))) (unary acc)) ≤ B := by
        simpa only [split] using fits
      obtain ⟨t, ht, run⟩ := count_body_more b (binary (a/2)) (unary acc) rawFits
      have flag_pos : 0 < size b := by
        cases b <;> simp only [size] <;> omega
      have nextFits : size (.p (binary (a/2)) (unary (acc+1))) ≤ B := by
        simp only [size, unary_size] at rawFits ⊢
        omega
      have tail := ih (a/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)) (acc+1) nextFits
      have result : acc + 1 + digits (a/2) = acc + digits a := by rw [digits_tail zero]; omega
      rw [result] at tail
      rw [split]
      apply (Eval.more run tail).weaken
      have positive : 0 < B := by simp only [size] at fits; omega
      calc
        t + 50*B*(size (binary (a/2))+1) + 1 ≤
            50*B + 50*B*(size (binary (a/2))+1) := by omega
        _ = 50*B*(size (binary (a/2))+2) := by ring
        _ ≤ 50*B*(size (.p b (binary (a/2)))+1) := by
          apply Nat.mul_le_mul_left
          simp only [size]
          omega

private theorem count_run (a : ℕ) :
    Eval countProg (binary a) (unary (Nat.log 2 a+1))
      (100*(size (binary a)+2)^2) := by
  by_cases zero : a = 0
  · subst a
    rw [bin_leaf]
    have run := Eval.no (y := .comp (.pair .skip .zero) (.loop countBody))
      (Eval.skip .z) ((Eval.zero .z).pair (Eval.zero .z))
    exact run.weaken (by decide)
  · let x := binary a
    have value : x = .p (flag (decide (a%2=1))) (binary (a/2)) := bin_step zero
    have guard : Eval .skip x (.p (flag (decide (a%2=1))) (binary (a/2))) (size x+1) := by
      rw [← value]
      exact Eval.skip x
    have seed := (Eval.skip x).pair (Eval.zero x)
    have loop := count_loop a (B := size x+2) 0 (by simp [x, size, unary]; omega)
    have done : unary (0 + digits a) = unary (Nat.log 2 a+1) := by simp [digits, zero]
    rw [done] at loop
    have run := Eval.yes (n := .pair .zero .zero) guard (seed.comp loop)
    change Eval countProg x (unary (Nat.log 2 a+1)) (100*(size x+2)^2)
    apply run.weaken
    rw [← value]
    change size x + 1 + (size x + 1 + (size x + 1) + size x + size x + 1 + 1 +
      50 * (size x + 2) * (size x + 1) + 1) + size x + size x + 1 ≤ 100 * (size x + 2)^2
    nlinarith [Nat.zero_le (size x)]

/-- The logarithmic binary width is computable as a unary iteration count. -/
theorem poly_bin_count {I : Type} {c : Ctx I} {a : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => Nat.log 2 (a i)+1) := by
  obtain ⟨p,k,evaluate⟩ := h
  let side (i : I) := c.base i ^ k + 2
  have sideBound : Bdd c.base side := bd_add (bd_pow c k) (bd_const c 2)
  have countBound : Bdd c.base (fun i => 100*(side i)^2) := by
    simpa only [pow_two] using bd_mul (bd_const c 100) (bd_mul sideBound sideBound)
  refine poly_make (.comp p countProg) (bd_add (bd_add (bd_pow c k) countBound) (bd_const c 1)) ?_
  intro i
  obtain ⟨v, rep, run⟩ := evaluate i
  change binary (a i) = v at rep
  subst v
  have sizeBound : size (binary (a i))+2 ≤ side i := Nat.add_le_add_right (eval_size run) 2
  refine ⟨_, rfl, (run.comp (count_run (a i))).weaken ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left sizeBound 2)) _) 1

end Lax610153Proofs
