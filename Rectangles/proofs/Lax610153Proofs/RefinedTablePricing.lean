import Lax610153Proofs.StoppedSweeps
import Lax610153Proofs.FastLiftParameters

namespace Lax610153Proofs
open Lax610153.FastLift
open Lax610153.Versions (base)

/-- Charge both boundary-hit segments and the fixed loss per row to the
current scale's row count. The square root is the square root of the
actual grouping size. -/
theorem separator_price {C c e n K j t : ℕ} (big : 4 ≤ c) (cap : 48384*K ≤ c)
    (size : C = c^4) (threshold : C^4 ≤ e)
    (loss : (j:ℝ) ≤ ((48384 * (K:ℝ)) / √((C^8 : ℕ):ℝ)) * (e * (n:ℝ)))
    (count : t ≤ 4*n+j) : C^4*j ≤ c*(e*n) ∧ C^2*t ≤ 2*c*(e*n) := by
  have Cpos : 0 < C := size.symm ▸ (pow_pos (by omega : 0 < c) 4)
  have rad : √((C^8 : ℕ):ℝ) = (C:ℝ)^4 := by
    push_cast
    rw [show (C:ℝ)^8 = ((C:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have divPos : (0:ℝ) < (C:ℝ)^4 := pow_pos (Nat.cast_pos.mpr Cpos) _
  have capReal : 48384*(K:ℝ) ≤ c := by exact_mod_cast cap
  have jReal : (j:ℝ) ≤ ((c:ℝ)/(C:ℝ)^4)*((e:ℝ)*(n:ℝ)) := by
    rw [rad] at loss
    exact loss.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right capReal divPos.le) (by positivity))
  have jReal' : (j:ℝ) * (C:ℝ)^4 ≤ (c:ℝ)*((e:ℝ)*(n:ℝ)) := by
    apply (le_div_iff₀ divPos).mp
    simpa only [div_mul_eq_mul_div] using jReal
  have jPrice : C^4*j ≤ c*(e*n) := by
    rw [Nat.mul_comm]
    exact_mod_cast jReal'
  refine ⟨jPrice,?_⟩
  have fixed : C^4*(4*n) ≤ c*(e*n) := calc
    _ ≤ e*(c*n) := Nat.mul_le_mul threshold (Nat.mul_le_mul_right _ big)
    _ = _ := by ring
  calc
    _ ≤ C^4*t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Cpos (by decide))
    _ ≤ C^4*(4*n+j) := Nat.mul_le_mul_left _ count
    _ = C^4*(4*n)+C^4*j := Nat.mul_add _ _ _
    _ ≤ c*(e*n)+c*(e*n) := Nat.add_le_add fixed jPrice
    _ = _ := by ring

/-- The constants in the stopped sweep fit the actual faster scales
and the two coefficients used to charge exceptions and separators. -/
theorem fast_sizes {i : ℕ} (pos : 1 ≤ i) :
    let m := m i
    let s := s i
    let r := groupSize i
    let K := sweepLimit m s r
    4 ≤ m ∧ 4 ≤ s ∧ 4096 ≤ r ∧ 1 ≤ K ∧
      8*K^2 ≤ gap i ∧ (C i)^4*K^2 ≤ gap i ∧ 256*i ≤ c i ∧
      48384*(base s)^m ≤ c i := by
  intro m s r K
  have hm : 1024 ≤ m := by unfold m Lax610153.FastLift.m; omega
  have hs : 1024 ≤ s := hm.trans (fast_m_le_s i)
  have hm' : 256*i ≤ m := by unfold m Lax610153.FastLift.m; omega
  have hb : 0 < base s := by unfold base; positivity
  have hPower : 0 < (base s)^m := pow_pos hb _
  have ms : 48384 ≤ m*s :=
    (by decide : 48384 ≤ 1024*1024).trans (Nat.mul_le_mul hm hs)
  have zLarge : 48384 ≤ Z i := ms.trans (Nat.le_mul_of_pos_right _ hPower)
  have zC : Z i ≤ c i := Nat.le_pow (by decide : 0 < 32)
  have cC : c i ≤ C i := Nat.le_pow (by decide : 0 < 4)
  have Cr : C i ≤ r := Nat.le_pow (by decide : 0 < 8)
  have rLarge : 4096 ≤ r := (by omega : 4096 ≤ Z i).trans (zC.trans (cC.trans Cr))
  let X := r*Z i
  have xp : 0 < X := Nat.mul_pos (by omega) (by omega)
  have eq : K = X^3 := rfl
  have price : K^2 ≤ H i := by
    rw [eq,← pow_mul]
    exact Nat.pow_le_pow_right xp (by decide : 3*2 ≤ 8)
  have scale := fast_gap_ge_target i
  have C4 : 8 ≤ (C i)^4 :=
    (by omega : 8 ≤ Z i).trans (zC.trans (cC.trans (Nat.le_pow (by decide : 0 < 4))))
  refine ⟨by omega,by omega,rLarge,eq ▸ pow_pos xp _,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul C4 price).trans scale
  · exact (Nat.mul_le_mul_left _ price).trans scale
  · exact hm'.trans ((Nat.le_mul_of_pos_right _ (by omega : 0 < s)).trans
      ((Nat.le_mul_of_pos_right _ hPower).trans zC))
  · exact (Nat.mul_le_mul_right _ ms).trans zC

end Lax610153Proofs
