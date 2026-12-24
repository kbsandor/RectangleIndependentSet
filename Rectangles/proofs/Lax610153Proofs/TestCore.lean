import Lax610153.Computing
import Lax610153Proofs.PolyNat
import Lax610153Proofs.PolyBool

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing

variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Data (B i)] {J : Type} {d : Ctx J} {r : J → I}

theorem access_pull {f : ∀ i, A i → B i} (h : Access c f) (e : Ext c d r) :
    Access d (fun j => f (r j)) :=
  fun u a => h (ext_trans e u) a

theorem poly_decide {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
    (h : Poly c (fun i => decide (p i))) (g : ∀ i, p i ↔ q i) :
    Poly c (fun i => decide (q i)) := by
  refine poly_congr h fun i => ?_
  exact decide_eq_decide.mpr (g i)

variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]

theorem tests_pull (h : TestsEq c A) (e : Ext c d r) :
    TestsEq d (fun j => A (r j)) :=
  fun u a b => h (ext_trans e u) a b

theorem tests_pair (a : TestsEq c A) (b : TestsEq c B) :
    TestsEq c (fun i => A i × B i) := by
  intro K z s x y u l h
  exact poly_decide (poly_and (a u (poly_fst l) (poly_fst h))
    (b u (poly_snd l) (poly_snd h))) (fun _ => Prod.ext_iff.symm)

theorem tests_nat (c : Ctx I) : TestsEq c (fun _ => ℕ) :=
  fun _ => poly_eq

theorem tests_fin (c : Ctx I) (n : I → ℕ) : TestsEq c (fun i => Fin (n i)) := by
  intro K z s x y u l h
  exact poly_decide (poly_eq (poly_fin_val l) (poly_fin_val h)) (fun _ => Fin.ext_iff.symm)

end Lax610153Proofs
