import Lax610153Proofs.SetQueryPred
import Lax610153Proofs.MemberBound

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type}
  [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {a : ∀ i, A i} {s t : ∀ i, Finset (A i)}

theorem poly_mem (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => decide (a i ∈ s i)) := by
  refine poly_decide (poly_exists (fun i b => a i = b) ls
    (fun ext _ hy => eq ext (poly_pull x ext) hy)) ?_
  intro i
  exact ⟨fun ⟨_,hb,rfl⟩ => hb, fun ha => ⟨_,ha,rfl⟩⟩

theorem poly_subset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊆ t i)) := by
  exact poly_decide (poly_all (fun i a => a ∈ t i) ls
    (fun ext _ ha => poly_mem (tests_pull eq ext) ha (poly_pull lt ext))) (fun _ => Iff.rfl)

theorem poly_ssubset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊂ t i)) :=
  poly_decide (poly_and (poly_subset eq ls lt) (poly_not (poly_subset eq lt ls)))
    (fun _ => lt_iff_le_not_ge.symm)

theorem poly_disjoint (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (Disjoint (s i) (t i))) := by
  exact poly_decide (poly_all (fun i a => a ∉ t i) ls
    (fun ext _ ha => poly_not (poly_mem (tests_pull eq ext) ha (poly_pull lt ext))))
    (fun _ => Finset.disjoint_left.symm)

theorem tests_set (eq : TestsEq c A) : TestsEq c (fun i => Finset (A i)) := by
  intro J d r x y ext hx hy
  have tests : TestsEq d (fun j => A (r j)) := tests_pull eq ext
  exact poly_decide (poly_and (poly_subset tests hx hy) (poly_subset tests hy hx))
    (fun _ => le_antisymm_iff.symm)

theorem poly_insert (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_cases (poly_mem eq x ls) ?_ ?_
  · intro J d r ext present
    exact poly_congr (poly_pull ls ext) (fun j => (Finset.insert_eq_of_mem (present j)).symm)
  · intro J d r ext absent
    exact poly_insert_new (poly_pull x ext) (poly_pull ls ext) absent

end Lax610153Proofs
