import Lax610153.CodeLength

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

/-- Every representation of a value has the value's canonical length. -/
theorem data_size {A : Type} [Data A] [Width A] [Sized A] {a : A} {t : T}
    (h : Rep a t) : size t = len a :=
  Sized.exact_size a t h

private theorem exact_unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+1+size (unary n) = 2*(n+1)+1
    rw [ih]
    omega

instance : Sized T where
  exact_size a t h := congrArg size (show a = t from h).symm

instance : Sized Bool where
  exact_size b t h := congrArg size (show flag b = t from h).symm

instance : Sized ℕ where
  exact_size n t h := (congrArg size (show unary n = t from h).symm).trans (exact_unary_size n)

instance (n : ℕ) : Sized (Fin n) where
  exact_size i t h := (congrArg size (show unary i.val = t from h).symm).trans (exact_unary_size i.val)

instance : Sized Bin where
  exact_size b t h := congrArg size (show binary b.val = t from h).symm

instance {A B : Type} [Data A] [Data B] [Width A] [Width B] [Sized A] [Sized B] :
    Sized (A × B) where
  exact_size u t h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    change 1+size a+size b = 1+len u.1+len u.2
    rw [data_size ha, data_size hb]

private theorem seqCode_size {A : Type} [Data A] [Width A] [Sized A]
    {l : List A} {t : T} (h : seqCode l t) :
    size t = 1 + (l.map fun a => 1 + len a).sum := by
  induction l generalizing t with
  | nil =>
    change t = .z at h
    subst t
    rfl
  | cons a l ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    rw [size, data_size hx, ih hy, List.map_cons, List.sum_cons]
    omega

instance {A : Type} [Data A] [Width A] [Sized A] : Sized (List A) where
  exact_size _ _ h := seqCode_size h

instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Finset A) where
  exact_size S t h := by
    classical
    obtain ⟨l,nodup,items,rep⟩ := h
    have eq : l.toFinset = S := by
      ext a
      exact List.mem_toFinset.trans (items a)
    change size t = 1 + ∑ a ∈ S, (1 + len a)
    rw [seqCode_size rep, ← eq, List.sum_toFinset _ nodup]

end Lax610153Proofs
