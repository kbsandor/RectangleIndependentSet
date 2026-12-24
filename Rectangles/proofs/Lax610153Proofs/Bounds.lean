import Lax610153.Computing

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.BitTree

theorem eval_size {p : Prog} {x y : T} {t : ℕ} (h : Eval p x y t) : size y ≤ t := by
  induction h <;> first | (simp only [size] at *; omega) | omega

theorem unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary,size,ih]
    omega

theorem flag_size (b : Bool) : size (flag b) ≤ 3 := by
  cases b <;> decide

theorem binary_size (n : ℕ) : size (binary n) ≤ 4*(Nat.log 2 n+1)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      rw [binary]
      simp [size]
    · have unfolds : size (binary n) =
          1 + size (flag (decide (n%2=1))) + size (binary (n/2)) := by
          conv => lhs; rw [binary]
          simp [zero,size]
      rw [unfolds]
      have bitBound := flag_size (decide (n%2=1))
      by_cases more : 2 ≤ n
      · have tailBound := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < (2 : ℕ)) more]
        omega
      · have one : n = 1 := by omega
        subst n
        have leafSize : size (binary 0) = 1 := by rw [binary]; rfl
        change 1 + size (flag (decide ((1 : ℕ)%2=1))) + size (binary 0) ≤
          4*(Nat.log 2 1+1)+1
        rw [leafSize]
        omega

theorem binary_lower (n : ℕ) : n < 2^(size (binary n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      exact Nat.pow_pos (by decide)
    · have tailBound := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
      have place : n < (2 : ℕ) ^ (size (binary (n/2)) + 1) := by
        rw [Nat.pow_succ]
        omega
      apply place.trans_le
      apply Nat.pow_le_pow_right (by decide)
      conv => rhs; rw [binary]
      simp [zero,size]
      omega

variable {I : Type} {c : Ctx I} {m n : I → ℕ}

theorem bd_const (c : Ctx I) (a : ℕ) : Bdd c.base (fun _ => a) := by
  refine ⟨Nat.clog 2 a, fun i => ?_⟩
  exact (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) a).trans
    (Nat.pow_le_pow_left (c.two i) _)

theorem bd_add (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i+n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨max e f+1, fun i => ?_⟩
  have basePos : 0 < c.base i := (by decide : 0 < (2 : ℕ)).trans_le (c.two i)
  have left := (he i).trans (Nat.pow_le_pow_right basePos (le_max_left e f))
  have right := (hf i).trans (Nat.pow_le_pow_right basePos (le_max_right e f))
  calc
    m i+n i ≤ (c.base i)^(max e f)+(c.base i)^(max e f) := Nat.add_le_add left right
    _ = (c.base i)^(max e f)*2 := (Nat.mul_two _).symm
    _ ≤ (c.base i)^(max e f)*c.base i := Nat.mul_le_mul_left _ (c.two i)
    _ = (c.base i)^(max e f+1) := (Nat.pow_succ _ _).symm

theorem bd_mul (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i*n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨e+f, fun i => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (he i) (hf i)

theorem bd_pow (c : Ctx I) (k : ℕ) : Bdd c.base (fun i => c.base i ^ k) :=
  ⟨k,fun _ => le_rfl⟩

theorem bd_mono {b : I → ℕ} (h : Bdd b m) (small : ∀ i, n i ≤ m i) : Bdd b n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => (small i).trans (hk i)⟩

end Lax610153Proofs
