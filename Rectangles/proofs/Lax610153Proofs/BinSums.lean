import Lax610153Proofs.MagnitudeMultiply
import Lax610153Proofs.SetFold
import Lax610153Proofs.MemberBound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type}
  {s : ∀ i, Finset (A i)}

private theorem binary_fits_of_power (d : I → ℕ) (degree : Bdd c.base d)
    (f : ∀ i, Finset (A i) → ℕ)
    (bounded : ∀ i u, u ⊆ s i → f i u ≤ 2^(d i)) :
    ∃ k : ℕ, ∀ i u, u ⊆ s i → len (Bin.mk (f i u)) ≤ c.base i ^ k := by
  obtain ⟨k, size⟩ := bd_add (bd_mul (bd_const c 4) (bd_add degree (bd_const c 1)))
    (bd_const c 1)
  refine ⟨k,fun i u sub => ?_⟩
  have log := Nat.log_mono_right (b := 2) (bounded i u sub)
  rw [Nat.log_pow (by decide)] at log
  exact (binary_size _).trans ((by omega : 4*(Nat.log 2 (f i u)+1)+1 ≤ 4*(d i+1)+1).trans (size i))

variable [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]

private theorem member_binary_value (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => Bin.mk (f (r j) (a j)))) :
    ∃ k : ℕ, ∀ i a, a ∈ s i → f i a ≤ 2^(c.base i ^ k) := by
  obtain ⟨k,length⟩ := poly_member_bound (fun i a => Bin.mk (f i a)) ls op
  refine ⟨k,fun i a ha => ?_⟩
  exact (binary_lower _).le.trans (Nat.pow_le_pow_right (by decide) (length i a ha))

variable [∀ i, DecidableEq (A i)]

/-- Sum polynomially computed magnitudes in the input set. The
accumulator is bounded in bits, even if its value is exponentially large. -/
theorem poly_bin_sum (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => Bin.mk (f (r j) (a j)))) :
    Poly c (fun i => Bin.mk (∑ a ∈ s i, f i a)) := by
  refine poly_fold_set (fun i u => Bin.mk (∑ a ∈ u, f i a))
    (fun i b a => Bin.mk (b.val + f i a)) ls (by simpa using poly_bin_const c 0) ?_ ?_ ?_
  · obtain ⟨k, values⟩ := member_binary_value f ls op
    refine binary_fits_of_power (fun i => (s i).card + c.base i ^ k)
      (bd_add (poly_card_bound ls) (bd_pow c k)) (fun i u => ∑ a ∈ u, f i a) ?_
    intro i u sub
    calc
      (∑ a ∈ u, f i a) ≤ ∑ _ ∈ u, (2 : ℕ)^(c.base i ^ k) :=
        Finset.sum_le_sum (fun a mem => values i a (sub mem))
      _ = u.card * 2^(c.base i ^ k) := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ (2 : ℕ)^((s i).card) * 2^(c.base i ^ k) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card sub).trans Nat.lt_two_pow_self.le)
      _ = _ := (pow_add _ _ _).symm
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,add_comm]
  · intro J d r b a ext member curr item
    exact poly_bin_add (a := fun j => (b j).val) curr (op ext member item)

/-- Multiply magnitudes in the input set. The product bit bound is
the number of factors times their common bit bound. -/
theorem poly_bin_prod (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => Bin.mk (f (r j) (a j)))) :
    Poly c (fun i => Bin.mk (∏ a ∈ s i, f i a)) := by
  refine poly_fold_set (fun i u => Bin.mk (∏ a ∈ u, f i a))
    (fun i b a => Bin.mk (b.val * f i a)) ls (by simpa using poly_bin_const c 1) ?_ ?_ ?_
  · obtain ⟨k, values⟩ := member_binary_value f ls op
    refine binary_fits_of_power (fun i => c.base i ^ k * (s i).card)
      (bd_mul (bd_pow c k) (poly_card_bound ls)) (fun i u => ∏ a ∈ u, f i a) ?_
    intro i u sub
    calc
      (∏ a ∈ u, f i a) ≤ ∏ _ ∈ u, (2 : ℕ)^(c.base i ^ k) :=
        Finset.prod_le_prod' (fun a mem => values i a (sub mem))
      _ = 2^(c.base i ^ k * u.card) := by rw [Finset.prod_const, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
  · intro i u a _ _ fresh
    rw [Finset.prod_insert fresh,mul_comm]
  · intro J d r b a ext member curr item
    exact poly_bin_mul (a := fun j => (b j).val) curr (op ext member item)

end Lax610153Proofs
