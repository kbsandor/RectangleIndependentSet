import Lax610153Proofs.PolyCore

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing

variable {I : Type} {c : Ctx I}
variable {A : I → Type} [∀ i, Data (A i)] {x y : ∀ i, A i}

private def restricted (c : Ctx I) (p : I → Prop) : Ctx {i // p i} where
  base i := c.base i
  tape i := c.tape i
  two i := c.two i
  fits := by
    obtain ⟨k,h⟩ := c.fits
    exact ⟨k,fun i => h i⟩

private theorem restrict_ext (c : Ctx I) (p : I → Prop) :
    Ext c (restricted c p) Subtype.val :=
  ⟨fun _ => rfl,poly_tape _⟩

private theorem poly_test {v : I → T} (g : Poly c v)
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) ≠ T.z) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) = T.z) → Poly d (fun j => x (r j))) : Poly c x := by
  obtain ⟨p,k,hp⟩ := g
  obtain ⟨q,l,hq⟩ := yes (restrict_ext c (fun i => v i ≠ T.z)) fun j => j.property
  obtain ⟨r,m,hr⟩ := no (restrict_ext c (fun i => v i = T.z)) fun j => j.property
  have gt := bd_pow c k
  refine poly_make (.test p q r)
    (bd_add (bd_add (bd_add (bd_add (bd_add gt (bd_pow c l)) (bd_pow c m))
      c.fits) gt) (bd_const c 1)) (fun i => ?_)
  obtain ⟨tag,code,guardEval⟩ := hp i
  change v i = tag at code
  have sizeTag := eval_size guardEval
  cases tag with
  | z =>
    obtain ⟨out,rep,branch⟩ := hr ⟨i,code⟩
    change Eval r (c.tape i) out (c.base i ^ m) at branch
    exact ⟨out,rep,(guardEval.no branch).weaken (by omega)⟩
  | p a b =>
    have nz : v i ≠ T.z := by simp [code]
    obtain ⟨out,rep,branch⟩ := hq ⟨i,nz⟩
    change Eval q (c.tape i) out (c.base i ^ l) at branch
    exact ⟨out,rep,(guardEval.yes branch).weaken (by omega)⟩

variable {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]

theorem poly_cases (g : Poly c (fun i => decide (p i)))
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, p (r j)) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, ¬ p (r j)) → Poly d (fun j => x (r j))) : Poly c x := by
  have test : Poly c (fun i => flag (decide (p i))) := poly_change g (fun _ _ rep => rep)
  refine poly_test test (fun e ready => yes e ?_) (fun e ready => no e ?_)
  · intro j
    by_contra notP
    exact ready j (by simp [flag,notP])
  · intro j isP
    simpa [flag,isP] using ready j

theorem poly_if (g : Poly c (fun i => decide (p i))) (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => if p i then x i else y i) := by
  refine poly_cases g (fun e all => poly_change (poly_pull h e) ?_)
    (fun e all => poly_change (poly_pull k e) ?_)
  · intro j a rep
    simpa only [if_pos (all j)] using rep
  · intro j a rep
    simpa only [if_neg (all j)] using rep

theorem poly_bool (c : Ctx I) (b : Bool) : Poly c (fun _ => b) := by
  cases b
  · exact poly_change (poly_z c) (fun _ _ rep => rep)
  · refine poly_make (.pair .zero .zero)
      (bd_add (bd_add (bd_add c.fits c.fits) c.fits) (bd_const c 5)) (fun i => ?_)
    exact ⟨.p .z .z,rfl,((Eval.zero (c.tape i)).pair (.zero _)).weaken (by simp [size]; omega)⟩

theorem poly_not (g : Poly c (fun i => decide (p i))) : Poly c (fun i => decide (¬p i)) := by
  refine poly_change (poly_if g (poly_bool c false) (poly_bool c true)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep

theorem poly_and (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∧ q i)) := by
  refine poly_change (poly_if g h (poly_bool c false)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep

theorem poly_or (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∨ q i)) := by
  refine poly_change (poly_if g (poly_bool c true) h) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep

theorem poly_iff (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ↔ q i)) := by
  refine poly_change (poly_if g h (poly_not h)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep

theorem poly_tag {x : I → T} (h : Poly c x) : Poly c (fun i => decide (x i ≠ T.z)) := by
  refine poly_test h (fun {J d r} _ all => poly_change (poly_bool d true) ?_)
    (fun {J d r} _ all => poly_change (poly_bool d false) ?_)
  · intro j a rep
    simpa [all j] using rep
  · intro j a rep
    simpa [all j] using rep

end Lax610153Proofs
