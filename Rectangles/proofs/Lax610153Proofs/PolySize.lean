import Lax610153Proofs.PolyCore
import Lax610153Proofs.Length

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)] {x : ∀ i, A i}

theorem poly_len (h : Poly c x) : Bdd c.base (fun i => len (x i)) := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨k,fun i => ?_⟩
  obtain ⟨y,r,t⟩ := h i
  exact (data_size r).symm.le.trans (eval_size t)

theorem poly_nat_bound {n : I → ℕ} (h : Poly c n) : Bdd c.base n :=
  bd_mono (poly_len h) (fun i => by change n i ≤ 2*n i+1; omega)

theorem poly_const (c : Ctx I) (n : ℕ) : Poly c (fun _ => n) := by
  induction n with
  | zero => exact poly_change (poly_z c) (fun _ _ r => r)
  | succ n ih =>
    apply poly_change (poly_pair (poly_z c) ih)
    rintro i _ ⟨a,b,ha,hb,rfl⟩
    change unary (n+1) = _
    rw [unary]
    exact congrArg₂ T.p ha hb

theorem poly_next {n : I → ℕ} (h : Poly c n) : Poly c (fun i => n i+1) := by
  apply poly_change (poly_pair (poly_z c) h)
  rintro i _ ⟨a,b,ha,hb,rfl⟩
  change unary (n i+1) = _
  rw [unary]
  exact congrArg₂ T.p ha hb

theorem poly_fin_val {n : I → ℕ} {x : ∀ i, Fin (n i)} (h : Poly c x) :
    Poly c (fun i => (x i).val) := poly_change h (fun _ _ r => r)

theorem poly_fin {n : I → ℕ} {x : ∀ i, Fin (n i)}
    (h : Poly c (fun i => (x i).val)) : Poly c x := poly_change h (fun _ _ r => r)

theorem len_pair {U V : Type} [Width U] [Width V] (u : U) (v : V) :
    len (u,v) = 1 + len u + len v := rfl

theorem len_nat (n : ℕ) : len n = 2*n+1 := rfl

theorem len_bin (n : ℕ) : len (Bin.mk n) = size (binary n) := rfl

theorem len_fin {n : ℕ} (i : Fin n) : len i = 2*i.val+1 := rfl

theorem len_bool (b : Bool) : len b ≤ 3 := flag_size b

omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_congr {x y : ∀ i, A i} (h : Poly c x) (he : ∀ i, x i = y i) : Poly c y :=
  funext he ▸ h

end Lax610153Proofs
