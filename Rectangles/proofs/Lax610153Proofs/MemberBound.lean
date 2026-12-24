import Lax610153Proofs.PolySize
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

theorem len_set_member {A : Type} [Width A] {a : A} {s : Finset A} (h : a ∈ s) :
    len a ≤ len s := by
  change len a ≤ 1 + ∑ x ∈ s, (1 + len x)
  have term := Finset.single_le_sum (f := fun x => 1 + len x) (fun _ _ => Nat.zero_le _) h
  omega

theorem len_set_mono {A : Type} [Width A] {s t : Finset A} (h : s ⊆ t) :
    len s ≤ len t := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + ∑ x ∈ t, (1 + len x)
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)) 1

theorem card_le_len {A : Type} [Width A] (s : Finset A) : s.card ≤ len s := by
  change s.card ≤ 1 + ∑ x ∈ s, (1 + len x)
  have h : (∑ _ ∈ s, (1 : ℕ)) ≤ ∑ x ∈ s, (1 + len x) :=
    Finset.sum_le_sum (fun _ _ => Nat.le_add_right _ _)
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one] at h
  omega

theorem len_set_bound {A : Type} [Width A] {s : Finset A} {m : ℕ}
    (h : ∀ a ∈ s, len a ≤ m) : len s ≤ 1+s.card*(1+m) := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + s.card * (1+m)
  have small : (∑ x ∈ s, (1 + len x)) ≤ ∑ _ ∈ s, (1 + m) :=
    Finset.sum_le_sum (fun x hx => Nat.add_le_add_left (h x hx) 1)
  rw [Finset.sum_const_nat (fun _ _ => rfl)] at small
  exact Nat.add_le_add_left small 1

private theorem seq_member {A : Type} [Data A] {a : A} {l : List A} {t : T}
    (enc : seqCode l t) (mem : a ∈ l) : ∃ x, Rep a x := by
  induction l generalizing t with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨u,v,hu,hv,_⟩ := enc
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨u,hu⟩
    · exact ih hv h

variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
  {s : ∀ i, Finset (A i)}

theorem poly_card_bound (ls : Poly c s) : Bdd c.base (fun i => (s i).card) :=
  bd_mono (poly_len ls) (fun i => card_le_len (s i))

/-- A uniform member computation bounds the representation lengths of all its results. -/
theorem poly_member_bound (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    ∃ k : ℕ, ∀ i a, a ∈ s i → len (f i a) ≤ c.base i ^ k := by
  have repr : ∀ i a, a ∈ s i → ∃ x, Rep a x := by
    obtain ⟨_,_,runs⟩ := ls
    intro i a ha
    obtain ⟨_,⟨_,_,mem,enc⟩,_⟩ := runs i
    exact seq_member enc ((mem a).mpr ha)
  let J := Σ i, {a : A i // a ∈ s i}
  let enc (j : J) := Classical.choose (repr j.1 j.2.val j.2.property)
  have rc (j : J) : Rep j.2.val (enc j) := Classical.choose_spec (repr j.1 j.2.val j.2.property)
  let d : Ctx J := {
    base := fun j => c.base j.1
    tape := fun j => .p (c.tape j.1) (enc j)
    two := fun j => c.two j.1
    fits := by
      obtain ⟨k,bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (poly_len ls)
      refine ⟨k, fun j => ?_⟩
      have h := (data_size (rc j)).le.trans (len_set_member j.2.property)
      exact (Nat.add_le_add_left h (1 + size (c.tape j.1))).trans (bound j.1) }
  have read : Poly d (fun j => (c.tape j.1, j.2.val)) := by
    refine poly_change (poly_tape d) (fun j t h => ?_)
    change d.tape j = t at h
    subst t
    exact ⟨_,_,rfl,rc j,rfl⟩
  have extend : Ext c d (fun j => j.1) := ⟨fun _ => rfl,poly_fst read⟩
  obtain ⟨k,bound⟩ := poly_len (op extend (fun j => j.2.property) (poly_snd read))
  exact ⟨k, fun i a ha => bound ⟨i,⟨a,ha⟩⟩⟩

end Lax610153Proofs
