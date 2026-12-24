import Lax610153Proofs.PolyCompatCore
import Lax610153Proofs.PolyGenerate

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram

private theorem poly_bool_and {I : Type} {c : Ctx I} {a b : I → Bool}
    (pa : Poly c a) (pb : Poly c b) : Poly c (fun i => a i && b i) := by
  have ha : Poly c (fun i => decide (a i = true)) :=
    poly_congr pa (fun i => by cases a i <;> decide)
  have hb : Poly c (fun i => decide (b i = true)) :=
    poly_congr pb (fun i => by cases b i <;> decide)
  exact poly_congr (poly_and ha hb) (fun i => by cases a i <;> cases b i <;> decide)

theorem poly_admissible {I : Type} {c : Ctx I} {n W : I → ℕ}
    {D : ∀ i, Descriptions (n i)} {R : ∀ i, Fin (n i) → Box ℕ}
    {X : ∀ i, Family (n i)} {S : ∀ i, Finset (Family (n i))}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R) (x : Poly c X) (s : Poly c S) :
    Poly c (fun i => decide (Admissible (D i) (W i) (graph (R i)) (X i) (S i))) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (A := fun i => Fin (n i)) (tests_fin c n)
  have proper := poly_all (fun i Y => Y ⊂ X i) s (by
    intro J d r Y ext _ hy
    exact poly_ssubset (tests_fin d (fun j => n (r j))) hy (poly_pull (r := r) x ext))
  have pairwise := poly_pairwise eq (fun i Y Z => Compatible (graph (R i)) Y Z) s (by
    intro J d r Y Z ext hy hz
    exact poly_compatible (R := fun j => R (r j)) (access_pull (f := R) pr ext) hy hz)
  have total := poly_sum (fun i Y => cost (D i) Y) s
    (fun e _ hy => poly_cost (poly_pull pd e) hy)
  have checks := poly_bool_and (poly_nonempty s)
    (poly_bool_and proper (poly_bool_and pairwise (poly_le total pw)))
  refine poly_congr checks fun j => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Admissible]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

end Lax610153Proofs
