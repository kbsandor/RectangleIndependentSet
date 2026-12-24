import Lax610153Proofs.PolyBool

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing

variable {I : Type} {c : Ctx I} {a : I → ℕ} {b : I → Bool}

private theorem bin_zero_code : binary 0 = T.z := by rw [binary]; rfl

private theorem bin_positive_code {n : ℕ} (nz : n ≠ 0) :
    binary n = T.p (flag (decide (n%2=1))) (binary (n/2)) := by
  conv_lhs => rw [binary]
  simp only [dif_neg nz]

private theorem bin_code_empty (n : ℕ) : binary n = T.z ↔ n = 0 := by
  by_cases h : n = 0
  · exact ⟨fun _ => h, fun e => e.symm ▸ bin_zero_code⟩
  · simp [bin_positive_code h, h]

private theorem poly_fixed_tree (c : Ctx I) (t : T) : Poly c (fun _ => t) := by
  induction t with
  | z => exact poly_z c
  | p a b ha hb =>
    apply poly_change (poly_pair ha hb)
    rintro i _ ⟨x,y,hx,hy,rfl⟩
    exact congrArg₂ T.p hx hy

/-- Fixed binary constants can be emitted by a finite program. -/
theorem poly_bin_const (c : Ctx I) (n : ℕ) : Poly c (fun _ => Bin.mk n) :=
  poly_change (poly_fixed_tree c (binary n)) fun _ _ rep => rep

theorem poly_bin_is_zero (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => decide (a i = 0)) := by
  have codes : Poly c (fun i => binary (a i)) := poly_change h fun _ _ rep => rep
  have tags := poly_tag codes
  simp only [ne_eq, bin_code_empty] at tags
  simpa only [ne_eq, not_not] using poly_not (p := fun i => a i ≠ 0) tags

private theorem poly_bin_unpair (h : Poly c (fun i => Bin.mk (a i))) (nz : ∀ i, a i ≠ 0) :
    Poly c (fun i => (decide (a i%2=1), Bin.mk (a i/2))) := by
  apply poly_change h
  intro i t rep
  change binary (a i) = t at rep
  rw [bin_positive_code (nz i)] at rep
  exact ⟨_,_,rfl,rfl,rep.symm⟩

/-- Inspect the least significant digit, with zero read as false. -/
theorem poly_bin_bit (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => decide (a i % 2 = 1)) := by
  refine poly_cases (poly_bin_is_zero h) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bool d false)
    intro j t rep
    simpa [zero j] using rep
  · intro J d r ext nz
    exact poly_fst (poly_bin_unpair (poly_pull h ext) nz)

/-- Remove the least significant digit. -/
theorem poly_bin_tail (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => Bin.mk (a i / 2)) := by
  refine poly_cases (poly_bin_is_zero h) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bin_const d 0)
    intro j t rep
    simpa [zero j] using rep
  · intro J d r ext nz
    exact poly_snd (poly_bin_unpair (poly_pull h ext) nz)

/-- Attach a new least significant digit and normalize the all-zero code. -/
theorem poly_bin_push (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c b) :
    Poly c (fun i => Bin.mk (2 * a i + if b i then 1 else 0)) := by
  have bit_true : Poly c (fun i => decide (b i = true)) := by simpa using k
  have bit_false : Poly c (fun i => decide (b i = false)) := by
    have opposite (i : I) : (¬ b i = true) = (b i = false) := by cases b i <;> simp
    simpa only [opposite] using poly_not bit_true
  refine poly_cases (poly_and (poly_bin_is_zero h) bit_false) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bin_const d 0)
    intro j t rep
    simpa [(zero j).1, (zero j).2] using rep
  · intro J d r ext nz
    apply poly_change (poly_pair (poly_pull k ext) (poly_pull h ext))
    rintro j t ⟨low,high,hl,hh,rfl⟩
    let n := 2 * a (r j) + if b (r j) then 1 else 0
    have half : n/2 = a (r j) := by
      dsimp [n]
      cases b (r j) <;> simp
      omega
    have lowBitFormula (v : ℕ) (digit : Bool) :
        decide ((2*v + if digit then 1 else 0)%2=1) = digit := by
      cases digit <;> simp
    have lowBit : decide (n%2=1) = b (r j) := lowBitFormula _ _
    have npos : n ≠ 0 := by
      intro zero
      have tailZero : a (r j) = 0 := by rw [zero] at half; omega
      have bitZero : b (r j) = false := by rw [zero] at lowBit; exact lowBit.symm
      exact nz j ⟨tailZero,bitZero⟩
    change binary n = T.p low high
    rw [bin_positive_code npos, half, lowBit]
    exact congrArg₂ T.p hl hh

end Lax610153Proofs
