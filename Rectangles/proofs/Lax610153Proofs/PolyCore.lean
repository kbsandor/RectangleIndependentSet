import Lax610153Proofs.Bounds

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing

variable {I J K : Type} {A B : I → Type} [∀ i, Data (A i)] [∀ i, Data (B i)]
  {c : Ctx I} {d : Ctx J} {e : Ctx K} {x : ∀ i, A i} {y : ∀ i, B i}

theorem poly_make (p : Prog) {t : I → ℕ} (cost : Bdd c.base t)
    (ok : ∀ i, ∃ a, Rep (x i) a ∧ Eval p (c.tape i) a (t i)) : Poly c x := by
  obtain ⟨k,h⟩ := cost
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := ok i
  exact ⟨a,r,v.weaken (h i)⟩

theorem poly_change (h : Poly c x) (g : ∀ i a, Rep (x i) a → Rep (y i) a) :
    Poly c y := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := h i
  exact ⟨a,g i _ r,v⟩

theorem poly_tape (c : Ctx I) : Poly c c.tape :=
  poly_make .skip (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.skip _⟩

theorem poly_z (c : Ctx I) : Poly c (fun _ => T.z) :=
  poly_make .zero (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.zero _⟩

theorem poly_pull {r : J → I} (h : Poly c x) (u : Ext c d r) :
    Poly d (fun j => x (r j)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨g,b,k⟩ := u.prev
  refine poly_make (.comp g f) (bd_add (bd_add (bd_pow d b) (bd_pow d a)) (bd_const d 1))
    (fun j => ?_)
  obtain ⟨s,rs,es⟩ := k j
  change c.tape (r j) = s at rs
  subst s
  obtain ⟨t,rt,et⟩ := h (r j)
  rw [← u.same j] at et
  exact ⟨t,rt,es.comp et⟩

theorem ext_refl (c : Ctx I) : Ext c c id := ⟨fun _ => rfl,poly_tape c⟩

theorem ext_trans {r : J → I} {s : K → J} (h : Ext c d r) (g : Ext d e s) :
    Ext c e (fun k => r (s k)) :=
  ⟨fun k => (g.same k).trans (h.same _),poly_pull h.prev g⟩

theorem bd_pull {m : I → ℕ} {r : J → I} (h : Bdd c.base m) (u : Ext c d r) :
    Bdd d.base (fun j => m (r j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun i => (u.same i).symm ▸ h (r i)⟩

theorem poly_pair (h : Poly c x) (g : Poly c y) : Poly c (fun i => (x i,y i)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨k,b,g⟩ := g
  have fcost := bd_pow c a
  have gcost := bd_pow c b
  refine poly_make (.pair f k)
    (bd_add (bd_add (bd_add (bd_add (bd_add fcost gcost) c.fits) fcost) gcost) (bd_const c 1))
    (fun i => ?_)
  obtain ⟨s,rs,es⟩ := h i
  obtain ⟨t,rt,et⟩ := g i
  exact ⟨.p s t, ⟨s,t,rs,rt,rfl⟩, (es.pair et).weaken (by
    have := eval_size es
    have := eval_size et
    omega)⟩

theorem poly_fst {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).1) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .fst)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨a,ha,(e.comp (.fst a b)).weaken (by omega)⟩

theorem poly_snd {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).2) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .snd)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨b,hb,(e.comp (.snd a b)).weaken (by omega)⟩

end Lax610153Proofs
