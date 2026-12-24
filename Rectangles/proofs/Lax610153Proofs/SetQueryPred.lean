import Lax610153Proofs.SetFold
import Lax610153Proofs.TestCore

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
  {s : ∀ i, Finset (A i)}

theorem poly_nonempty (ls : Poly c s) : Poly c (fun i => decide ((s i).Nonempty)) := by
  obtain ⟨l,read,_,items⟩ := poly_set_list ls
  refine poly_congr (poly_list_nonempty read) fun i => ?_
  cases eq : l i with
  | nil =>
    have none : ¬ (s i).Nonempty := by
      rintro ⟨a,ha⟩
      simpa [eq] using (items i a).mpr ha
    simp [none]
  | cons a rest =>
    have found : (s i).Nonempty := ⟨a,(items i a).mp (by rw [eq]; exact List.mem_cons_self)⟩
    simp [found]

theorem poly_isEmpty [∀ i, DecidableEq (A i)] (ls : Poly c s) : Poly c (fun i => decide (s i = ∅)) :=
  poly_decide (poly_not (poly_nonempty ls)) (fun _ => Finset.not_nonempty_iff_eq_empty)

variable [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]

/-- Evaluate a uniformly computable predicate on all represented set members. -/
theorem poly_all (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∀ a ∈ s i, p i a)) := by
  refine poly_fold_set (B := fun _ => Bool) (fun i u => decide (∀ a ∈ u, p i a))
    (fun i b a => b && decide (p i a)) ls ?_ ?_ ?_ ?_
  · exact poly_congr (poly_bool c true) (fun _ => by simp)
  · refine ⟨2, fun i u _ => (len_bool _).trans ?_⟩
    exact (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (c.two i) _)
  · intro i u a _ _ _
    by_cases yes : p i a <;> simp [yes]
  · intro J d r b a ext mem hb ha
    have guard : Poly d (fun j => decide (b j = true)) :=
      poly_congr hb (fun j => by cases b j <;> decide)
    refine poly_congr (poly_and guard (op ext mem ha)) (fun j => ?_)
    cases b j <;> simp

/-- The existential query uses the complement of the universal query. -/
theorem poly_exists (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∃ a ∈ s i, p i a)) := by
  have all := poly_all (fun i a => ¬ p i a) ls (fun e mem ha => poly_not (op e mem ha))
  exact poly_decide (poly_not all) (fun _ => by simp [not_forall])

end Lax610153Proofs
