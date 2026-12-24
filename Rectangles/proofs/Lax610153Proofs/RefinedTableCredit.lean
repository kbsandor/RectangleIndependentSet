import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

namespace Lax610153Proofs

private theorem credit_scale_bounds {c K L : ℕ} (hc : 8 ≤ c) (_hK : 1 ≤ K)
    (scale : (c^4)^4*K^2 ≤ L) :
    (c^4)^2*K ≤ L ∧ 18*K^2 ≤ L := by
  constructor
  · calc
      (c^4)^2*K ≤ ((c^4)^2*K)^2 := Nat.le_pow (by decide : 0 < 2)
      _ = (c^4)^4*K^2 := by ring
      _ ≤ L := scale
  · have big : 18 ≤ (c^4)^4 := calc
      18 ≤ 8^2 := by decide
      _ ≤ c^2 := Nat.pow_le_pow_left hc _
      _ ≤ c^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ (c^4)^4 := Nat.le_pow (by decide : 0 < 4)
    exact (Nat.mul_le_mul_right (K^2) big).trans scale

private theorem fast_credit_step {c K L d e u q q' a a' t' z loss : ℕ} :
    let C := c^4
    let γ := 16*K^2
    8 ≤ c → 1 ≤ K → C^4*K^2 ≤ L → d = L*e →
    L^2*u ≤ a+2*q' → a' ≤ a+8*K^2*(2*q+u) →
    C^2*loss ≤ 2*c*(e*q') →
    C^2*γ*t' ≤ e*(γ*c*q'+a') + γ*C*z →
    C^2*γ*(t'+loss+K*d*u) ≤ e*((γ+2)*a+γ*q+4*γ*c*q') + γ*C*z := by
  intro C γ hc hK scale hd hu ha hLoss hNext
  obtain ⟨one,Llarge⟩ := credit_scale_bounds hc hK scale
  have small : 8*K^2 ≤ L^2 :=
    ((Nat.mul_le_mul_right (K^2) (by decide : 8 ≤ 18)).trans Llarge).trans
      (Nat.le_pow (by decide : 0 < 2))
  have hU : 8*K^2*u ≤ a+2*q' := (Nat.mul_le_mul_right u small).trans hu
  have hA : a' ≤ 2*a+γ*q+2*q' := calc
    _ ≤ a+8*K^2*(2*q+u) := ha
    _ = a+γ*q+8*K^2*u := by unfold γ; ring
    _ ≤ _ := by omega
  have hP : C^2*γ*(K*d*u) ≤ e*(γ*(a+2*q')) := calc
    _ = e*γ*(((C^2*K)*L)*u) := by rw [hd]; ring
    _ ≤ e*γ*(L^2*u) := by
      rw [pow_two L]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ one))
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (e*γ) hu
  have hF : C^2*γ*loss ≤ e*(2*γ*c*q') := calc
    _ = γ*(C^2*loss) := by ring
    _ ≤ γ*(2*c*(e*q')) := Nat.mul_le_mul_left _ hLoss
    _ = _ := by ring
  have hT : C^2*γ*t' ≤ e*(γ*c*q'+(2*a+γ*q+2*q'))+γ*C*z :=
    hNext.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left hA _)) _)
  have γlarge : 16 ≤ γ := by
    have h := Nat.pow_le_pow_left hK 2
    exact (show 16 ≤ 16*1^2 by decide).trans (Nat.mul_le_mul_left _ h)
  have mulBound : 2*γ+2 ≤ γ*c :=
    (by omega : 2*γ+2 ≤ γ*4).trans (Nat.mul_le_mul_left _ (by omega))
  have coeff : 3*γ*c+2*γ+2 ≤ 4*γ*c := calc
    _ = 3*γ*c+(2*γ+2) := by ring
    _ ≤ 3*γ*c+γ*c := Nat.add_le_add_left mulBound _
    _ = _ := by ring
  calc
    _ = C^2*γ*t'+C^2*γ*loss+C^2*γ*(K*d*u) := by ring
    _ ≤ (e*(γ*c*q'+(2*a+γ*q+2*q'))+γ*C*z)+e*(2*γ*c*q')+e*(γ*(a+2*q')) :=
      Nat.add_le_add (Nat.add_le_add hT hF) hP
    _ = e*((γ+2)*a+γ*q+(3*γ*c+2*γ+2)*q')+γ*C*z := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ coeff) _)) _

/-- Per-step credits for the grouped faster scales. The geometric loss
and the selected-prefix term are both paid by the same scalar recurrence. -/
theorem fast_credit {c K L d e u q q' b a a' t' z loss : ℕ} :
    let C := c^4
    let γ := 16*K^2
    8 ≤ c → 1 ≤ K → C^4*K^2 ≤ L → d = L*e →
    L^2*u ≤ a+2*q' → a' ≤ a+8*K^2*(2*q+u) → q' ≤ c*(q+b) →
    C^2*loss ≤ 2*c*(e*q') →
    C^2*γ*t' ≤ e*(γ*c*q'+a') + γ*C*z →
    C^2*γ*(t'+loss+K*d*u) ≤ d*(γ*c*q+a) + γ*C*(e*b+z) := by
  intro C γ hc hK scale hd hu ha hq hLoss hNext
  have step := fast_credit_step hc hK scale hd hu ha hLoss hNext
  have hKsq : 1 ≤ K^2 := pow_pos (by omega : 0 < K) _
  obtain ⟨_,Llarge⟩ := credit_scale_bounds hc hK scale
  have hγ : γ+2 ≤ L := by
    have := (show γ+2 ≤ 18*K^2 by dsimp only [γ]; omega)
    exact this.trans Llarge
  have hC : 4*c^2 ≤ C := calc
    _ ≤ c^2*c^2 := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 8^2).trans (Nat.pow_le_pow_left hc _))
    _ = _ := by unfold C; ring
  have small : 4*c^2+1 ≤ L*c := calc
    _ ≤ 5*c^2 := by have := Nat.pow_pos (by omega : 0 < c) (n:=2); omega
    _ ≤ C := calc
      _ ≤ c^2*c^2 := Nat.mul_le_mul_right _ ((by decide : 5 ≤ 8^2).trans (Nat.pow_le_pow_left hc _))
      _ = _ := by unfold C; ring
    _ ≤ L := (Nat.le_pow (by decide : 0 < 4)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < K^2)).trans scale)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have inside : (γ+2)*a+γ*q+4*γ*c*q' ≤ L*(γ*c*q+a)+γ*C*b := calc
    _ ≤ (γ+2)*a+γ*q+4*γ*c*(c*(q+b)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
    _ = (γ+2)*a+γ*(4*c^2+1)*q+γ*(4*c^2)*b := by ring
    _ ≤ L*a+γ*(L*c)*q+γ*C*b := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hγ)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC))
    _ = _ := by ring
  refine step.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ inside) _).trans_eq ?_)
  rw [hd]
  ring

/-- The initial version is charged directly to the first nonempty
batch of spines, without credit from a preceding scale. -/
theorem fast_credit_initial {c K L d e u q q' b a a' t' z loss : ℕ} :
    let C := c^4
    let γ := 16*K^2
    8 ≤ c → 1 ≤ K → C^4*K^2 ≤ L → d = L*e →
    L^2*u ≤ a+2*q' → a' ≤ a+8*K^2*(2*q+u) → q' ≤ c*(q+b) →
    1 ≤ b → q ≤ c → a = 0 →
    C^2*loss ≤ 2*c*(e*q') →
    C^2*γ*t' ≤ e*(γ*c*q'+a') + γ*C*z →
    C^2*γ*(t'+loss+K*d*u) ≤ γ*C*(e*b+z) := by
  intro C γ hc hK scale hd hu ha hq hb hqc ha0 hLoss hNext
  have step := fast_credit_step hc hK scale hd hu ha hLoss hNext
  have qB : q ≤ c*b := hqc.trans (Nat.le_mul_of_pos_right _ hb)
  have q'B : q' ≤ c*((c+1)*b) := hq.trans
    (Nat.mul_le_mul_left _ (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right qB _))
  have c43 : 4*c^2 ≤ c^3 := by
    rw [pow_succ c 2, mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have c3 : c ≤ c^3 := Nat.le_pow (by decide : 0 < 3)
  have coeff : c+4*c^2*(c+1) ≤ C := calc
    _ = c+4*c^3+4*c^2 := by ring
    _ ≤ c^3+4*c^3+c^3 := Nat.add_le_add (Nat.add_le_add_right c3 _) c43
    _ = 6*c^3 := by ring
    _ ≤ _ := by
      unfold C
      rw [pow_succ c 3, mul_comm 6]
      exact Nat.mul_le_mul_left _ (by omega)
  have inside : (γ+2)*a+γ*q+4*γ*c*q' ≤ γ*C*b := calc
    _ ≤ γ*(c*b)+4*γ*c*(c*((c+1)*b)) := by
      rw [ha0,mul_zero,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ qB) (Nat.mul_le_mul_left _ q'B)
    _ = γ*(c+4*c^2*(c+1))*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ coeff)
  exact step.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ inside) _).trans_eq (by ring))

/-- The total credit from all batches yields the required geometric loss
after the scale coefficient and the retained cardinalities are normalized. -/
theorem fast_credit_loss {k c M t : ℕ} (hk : 1 ≤ k) (hc : 256*k ≤ c)
    (bd : (c^4)^2*t ≤ c^4*(2*M)) :
    (t : ℚ) ≤ 1/(128*(k:ℚ)) * (M:ℚ) := by
  have cpos : 0 < c := by omega
  have cap : (c^4)*t ≤ 2*M := by
    rw [pow_two, Nat.mul_assoc] at bd
    exact Nat.le_of_mul_le_mul_left bd (pow_pos cpos _)
  have hc4 : 256*k ≤ c^4 := hc.trans (Nat.le_pow (by decide : 0 < 4))
  have mul : (256*k)*t ≤ 2*M := (Nat.mul_le_mul_right _ hc4).trans cap
  have qMul : (256*(k:ℚ))*(t:ℚ) ≤ 2*(M:ℚ) := by exact_mod_cast mul
  have kpos : (0:ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℚ) < 128*(k:ℚ))]
  linarith

end Lax610153Proofs
