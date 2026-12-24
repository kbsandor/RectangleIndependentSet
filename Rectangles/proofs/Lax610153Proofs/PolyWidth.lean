import Lax610153Proofs.PolyNat
import Lax610153Proofs.WidthCorrect
import Mathlib.Tactic.Positivity

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength Lax610153.CappedWidth

theorem poly_cappedMul {I : Type} {c : Ctx I} {cap a b : I → ℕ}
    (pcap : Poly c cap) (pa : Poly c a) (pb : Poly c b) :
    Poly c (fun i => cappedMul (cap i) (a i) (b i)) :=
  poly_min pcap (poly_mul (poly_min pcap pa) (poly_min pcap pb))

theorem poly_cappedPow {I : Type} {c : Ctx I} {cap base exponent : I → ℕ}
    (pcap : Poly c cap) (pbase : Poly c base) (pexponent : Poly c exponent) :
    Poly c (fun i => cappedPow (cap i) (base i) (exponent i)) := by
  apply poly_congr (y := fun i => cappedPow (cap i) (base i) (exponent i)) ?_
    (fun i => (capped_pow_eq (cap i) (base i) (exponent i)).symm)
  obtain ⟨k, small⟩ := poly_len pcap
  refine poly_iter (fun i j => min (cap i) (base i ^ j)) pexponent ?_ ⟨k, ?_⟩ ?_
  · exact poly_congr (poly_min pcap (poly_const c 1)) (fun i => by rw [pow_zero])
  · intro i j _
    simp only [len_nat] at small ⊢
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (min_le_left _ _)) 1).trans (small i)
  · intro J d r u ext _ _ old
    have product := poly_mul old (poly_pull pbase ext)
    refine poly_congr (poly_min (poly_pull pcap ext) product) (fun j => ?_)
    rw [pow_succ, clamp_mul_left]

private theorem width_ge_param (k : ℕ) : k ≤ Lax610153.Dissection.width k := by
  by_cases zero : k = 0
  · simp [zero]
  · have pos : 0 < k := Nat.pos_of_ne_zero zero
    let m := 16 * (64 * k)
    let s := 40 * (64 * k)
    let K := (20 * s^3)^m
    let C := (m * s * K)^128
    change k ≤ (2:ℕ)^(130 * (8 * C^2 * (64 * k)))
    have posC : 0 < C := by dsimp [C, K, m, s]; positivity
    calc
      k = 1*k := (one_mul k).symm
      _ ≤ (130 * (8 * C^2 * 64)) * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (by positivity))
      _ = 130 * (8 * C^2 * (64 * k)) := by ac_rfl
      _ ≤ (2:ℕ)^(130 * (8 * C^2 * (64 * k))) := Nat.lt_two_pow_self.le

theorem cappedWidth_clamp (n k : ℕ) :
    cappedWidth n (min (n+1) k) = cappedWidth n k := by
  by_cases le : k ≤ n+1
  · rw [min_eq_right le]
  · have ge : n+1 ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge le)
    rw [min_eq_left ge, capped_width, capped_width,
      min_eq_left (width_ge_param (n+1)), min_eq_left (ge.trans (width_ge_param k))]

private theorem poly_width_from_unary {I : Type} {c : Ctx I} {n k : I → ℕ}
    (pn : Poly c n) (pk : Poly c k) : Poly c (fun i => cappedWidth (n i) (k i)) := by
  let cap := poly_next pn
  let den := poly_mul (poly_const c 64) pk
  let m := poly_mul (poly_const c 16) den
  let s := poly_cappedMul cap (poly_const c 40) den
  let cube := poly_cappedMul cap (poly_cappedMul cap s s) s
  let K := poly_cappedPow cap (poly_cappedMul cap (poly_const c 20) cube) m
  let C := poly_cappedPow cap (poly_cappedMul cap (poly_cappedMul cap m s) K) (poly_const c 128)
  let a := poly_cappedMul cap (poly_cappedMul cap (poly_const c 8) (poly_cappedMul cap C C)) den
  exact poly_cappedPow cap (poly_const c 2) (poly_cappedMul cap (poly_const c 130) a)

theorem poly_cappedWidth {I : Type} {c : Ctx I} {n k : I → ℕ}
    (pn : Poly c n) (pk : Poly c (fun i => min (n i+1) (k i))) :
    Poly c (fun i => cappedWidth (n i) (k i)) :=
  poly_congr (poly_width_from_unary pn pk) (fun i => cappedWidth_clamp (n i) (k i))

end Lax610153Proofs
