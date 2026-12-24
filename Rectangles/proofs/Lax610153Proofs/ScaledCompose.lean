import Lax610153Proofs.PolyCore
import Lax610153.Computing

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing

variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Data (B i)] {x : ∀ i, A i} {y : ∀ i, B i} {f : I → ℕ}

/-- Compute the argument once and keep it with the ambient tape. -/
theorem scaled_bind (pos : ∀ i, 0 < f i) (h : Poly c x)
    (use : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → Poly d (fun j => x (r j)) →
        Scaled d (fun j => f (r j)) (fun j => y (r j))) :
    Scaled c f y := by
  obtain ⟨prepare,k,prepared⟩ := poly_pair (poly_tape c) h
  let J := Σ i : I, {t : T // Rep (x i) t ∧ size t ≤ c.base i ^ k}
  let d : Ctx J := {
    base := fun j => c.base j.1
    tape := fun j => .p (c.tape j.1) j.2.val
    two := fun j => c.two j.1
    fits := by
      obtain ⟨b,bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (bd_pow c k)
      exact ⟨b,fun j =>
        (Nat.add_le_add_left j.2.property.2 (1+size (c.tape j.1))).trans (bound j.1)⟩ }
  have read : Poly d (fun j => (c.tape j.1, x j.1)) :=
    poly_change (poly_tape d) (by
      intro j t eq
      change d.tape j = t at eq
      subst t
      exact ⟨_,_,rfl,j.2.property.1,rfl⟩)
  have ext : Ext c d (fun j => j.1) := ⟨fun _ => rfl,poly_fst read⟩
  obtain ⟨body,m,execute⟩ := use ext (poly_snd read)
  obtain ⟨l,bound⟩ := bd_add (bd_add (bd_pow c k) (bd_pow c m)) (bd_const c 1)
  refine ⟨.comp prepare body,l,fun i => ?_⟩
  obtain ⟨_,⟨tape,code,tapeRep,codeRep,rfl⟩,done⟩ := prepared i
  change c.tape i = tape at tapeRep
  subst tape
  have codeBound : size code ≤ c.base i ^ k := by
    have sz := eval_size done
    simp only [size] at sz
    omega
  obtain ⟨out,rep,run⟩ := execute ⟨i,⟨code,codeRep,codeBound⟩⟩
  refine ⟨out,rep,(done.comp run).weaken ?_⟩
  change c.base i ^ k + f i * c.base i ^ m + 1 ≤ f i * c.base i ^ l
  calc
    _ ≤ f i * c.base i ^ k + f i * c.base i ^ m + f i * 1 :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos i)) (Nat.le_refl _))
        (Nat.le_mul_of_pos_left _ (pos i))
    _ = f i * (c.base i ^ k + c.base i ^ m + 1) := by simp only [Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (bound i)

private def restrict (c : Ctx I) (p : I → Prop) : Ctx {i // p i} where
  base i := c.base i.val
  tape i := c.tape i.val
  two i := c.two i.val
  fits := by
    obtain ⟨k,hk⟩ := c.fits
    exact ⟨k,fun i => hk i.val⟩

private theorem restrict_ext (c : Ctx I) (p : I → Prop) : Ext c (restrict c p) Subtype.val :=
  ⟨fun _ => rfl,poly_tape _⟩

/-- Charge a polynomial guard and the scaled execution of the selected branch. -/
theorem scaled_cases {p : I → Prop} [∀ i, Decidable (p i)] (pos : ∀ i, 0 < f i)
    (h : Poly c (fun i => decide (p i)))
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, p (r j)) → Scaled d (fun j => f (r j)) (fun j => y (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, ¬p (r j)) → Scaled d (fun j => f (r j)) (fun j => y (r j))) :
    Scaled c f y := by
  obtain ⟨guard,k,evalGuard⟩ := h
  obtain ⟨onYes,m,evalYes⟩ := yes (restrict_ext c p) Subtype.property
  obtain ⟨onNo,n,evalNo⟩ := no (restrict_ext c (fun i => ¬p i)) Subtype.property
  let overhead i := c.base i ^ k + size (c.tape i) + c.base i ^ k + 1
  have overheadBound : Bdd c.base overhead :=
    bd_add (bd_add (bd_add (bd_pow c k) c.fits) (bd_pow c k)) (bd_const c 1)
  obtain ⟨l,bound⟩ := bd_add overheadBound (bd_add (bd_pow c m) (bd_pow c n))
  have cost (i : I) {tag branch : ℕ} (tagBound : tag ≤ c.base i ^ k)
      (branchBound : branch ≤ c.base i ^ m + c.base i ^ n) :
      c.base i ^ k + f i * branch + size (c.tape i) + tag + 1 ≤ f i * c.base i ^ l := by
    have costBranch := Nat.mul_le_mul_left (f i) branchBound
    calc
      _ ≤ overhead i + f i * (c.base i ^ m + c.base i ^ n) := by
        dsimp only [overhead]
        omega
      _ ≤ f i * overhead i + f i * (c.base i ^ m + c.base i ^ n) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (pos i)) _
      _ = f i * (overhead i + (c.base i ^ m + c.base i ^ n)) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (bound i)
  refine ⟨.test guard onYes onNo,l,fun i => ?_⟩
  obtain ⟨tag,rep,run⟩ := evalGuard i
  change flag (decide (p i)) = tag at rep
  by_cases live : p i
  · have eq : .p T.z T.z = tag := by simpa [flag,live] using rep
    rw [← eq] at run
    obtain ⟨out,ry,branch⟩ := evalYes ⟨i,live⟩
    change Eval onYes (c.tape i) out (f i * c.base i ^ m) at branch
    exact ⟨out,ry,(run.yes branch).weaken (cost i (eval_size run) (Nat.le_add_right _ _))⟩
  · have eq : T.z = tag := by simpa [flag,live] using rep
    rw [← eq] at run
    obtain ⟨out,ry,branch⟩ := evalNo ⟨i,live⟩
    change Eval onNo (c.tape i) out (f i * c.base i ^ n) at branch
    exact ⟨out,ry,(run.no branch).weaken (cost i (eval_size run) (Nat.le_add_left _ _))⟩

end Lax610153Proofs
