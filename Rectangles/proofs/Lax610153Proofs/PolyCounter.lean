import Lax610153Proofs.PolySize
import Lax610153Proofs.PolyBool

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {n : I → ℕ}

theorem poly_ne_zero (h : Poly c n) : Poly c (fun i => decide (n i ≠ 0)) := by
  have p : Poly c (fun i => unary (n i)) := poly_change h (fun _ _ r => r)
  refine poly_congr (poly_tag p) (fun i => ?_)
  cases n i <;> simp [unary]

theorem poly_pred (h : Poly c n) : Poly c (fun i => n i - 1) := by
  refine poly_cases (poly_ne_zero h) ?_ ?_
  · intro J d r e ne
    have p : Poly d (fun j => (T.z,n (r j)-1)) := by
      refine poly_change (poly_pull h e) (fun j t code => ?_)
      change unary (n (r j)) = t at code
      have hj := ne j
      cases e0 : n (r j) with
      | zero => exact (hj e0).elim
      | succ m =>
        exact ⟨.z,unary m,rfl,rfl,by rw [← code,e0,unary]⟩
    exact poly_snd p
  · intro J d r _ he
    exact poly_congr (poly_const d 0) (fun j => by have := he j; omega)

end Lax610153Proofs
