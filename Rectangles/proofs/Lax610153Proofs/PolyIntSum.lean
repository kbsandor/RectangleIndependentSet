import Lax610153Proofs.PolyInt
import Lax610153Proofs.SetFold
import Lax610153Proofs.MemberBound

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Signed

private theorem sum_natAbs_le {A : Type} (s : Finset A) (f : A → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    rw [Finset.sum_insert fresh, Finset.sum_insert fresh]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem poly_int_sum {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)] [∀ i, DecidableEq (A i)]
    {s : ∀ i, Finset (A i)} (f : ∀ i, A i → ℤ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => ∑ a ∈ s i, f i a) := by
  refine poly_fold_set (fun i u => ∑ a ∈ u, f i a) (fun i b a => b + f i a) ls
    (poly_congr (poly_int_const c 0) (fun _ => Finset.sum_empty.symm)) ?_ ?_ ?_
  · obtain ⟨k,memberLen⟩ := poly_member_bound f ls op
    have budget := bd_add (bd_mul (bd_const c 2) (bd_mul (poly_card_bound ls) (bd_pow c k)))
      (bd_const c 5)
    obtain ⟨l,bound⟩ := budget
    refine ⟨l,fun i u hu => ?_⟩
    have sizes : ∀ a ∈ u, (f i a).natAbs ≤ (c.base i)^k := by
      intro a mem
      apply Nat.le_trans ?_ (memberLen i a (hu mem))
      change (f i a).natAbs ≤ 1 + size (flag (decide (f i a < 0))) + (2*(f i a).natAbs+1)
      omega
    have absBound : (∑ a ∈ u, f i a).natAbs ≤ (s i).card * (c.base i)^k := by
      calc
        (∑ a ∈ u, f i a).natAbs ≤ ∑ a ∈ u, (f i a).natAbs := sum_natAbs_le u (f i)
        _ ≤ ∑ _ ∈ u, (c.base i)^k := Finset.sum_le_sum sizes
        _ = u.card * (c.base i)^k := Finset.sum_const_nat (fun _ _ => rfl)
        _ ≤ (s i).card * (c.base i)^k := Nat.mul_le_mul_right _ (Finset.card_le_card hu)
    exact (len_int _).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 absBound) 5).trans (bound i))
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,add_comm]
  · intro J d r b a ext member curr item
    exact poly_int_add curr (op ext member item)

end Lax610153Proofs
