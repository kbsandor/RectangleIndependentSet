import Lax610153Proofs.SetQuery
import Lax610153Proofs.SetRange
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]

open Finset

variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
  {s t : ∀ i, Finset (A i)}

omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_singleton {a : ∀ i, A i} (x : Poly c a) :
    Poly c (fun i => ({a i} : Finset (A i))) :=
  poly_change (poly_insert_new x (poly_empty c A) (by simp)) (by simp)

theorem len_union {U : Type} [Width U] [DecidableEq U] (s t : Finset U) :
    len (s ∪ t) ≤ len s + len t := by
  let w := fun a : U => 1 + len a
  change 1 + (∑ a ∈ s ∪ t, w a) ≤ 1 + (∑ a ∈ s, w a) + (1 + (∑ a ∈ t, w a))
  have := Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=w)
  omega

theorem poly_union (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => s i ∪ t i) := by
  refine poly_fold_set (fun i u => u ∪ t i) (fun _ b a => insert a b) ls
    (by simpa using lt) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := bd_add (poly_len ls) (poly_len lt)
    exact ⟨k,fun i u h => (len_union u (t i)).trans
      ((Nat.add_le_add_right (len_set_mono h) _).trans (hk i))⟩
  · intro J d r b a e _ pb pa
    exact poly_insert (tests_pull eq e) pa pb

theorem poly_image (eq : TestsEq c B) (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).image (f i)) := by
  refine poly_fold_set (fun i u => u.image (f i)) (fun i b a => insert (f i a) b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1)
      (bd_mul (poly_card_bound ls) (bd_add (bd_const c 1) (bd_pow c k)))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    refine (len_set_bound (m := c.base i ^ k) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (card_image_le.trans (card_le_card h))) _)
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hk i a (h ha)
  · intro J d r b a e ha pb pa
    exact poly_insert (tests_pull eq e) (op e ha pa) pb

theorem len_biUnion {U V : Type} [Width V] [DecidableEq V]
    (s : Finset U) (f : U → Finset V) {m : ℕ} (h : ∀ a ∈ s, len (f a) ≤ m) :
    len (s.biUnion f) ≤ 1+s.card*m := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [biUnion_empty,card_empty]
    change 1 + (∑ x ∈ (∅ : Finset V), (1 + len x)) ≤ _
    simp
  | @insert a s ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha, Nat.add_mul, one_mul]
    have p := ih (fun b hb => h b (mem_insert_of_mem hb))
    exact (len_union _ _).trans (by have := h a (mem_insert_self _ _); omega)

theorem poly_biUnion (eq : TestsEq c B) (f : ∀ i, A i → Finset (B i)) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).biUnion (f i)) := by
  refine poly_fold_set (fun i u => u.biUnion (f i)) (fun i b a => f i a ∪ b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1) (bd_mul (poly_card_bound ls) (bd_pow c k))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    exact (len_biUnion u (f i) (fun a ha => hk i a (h ha))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card h)) _)
  · intro J d r b a e ha pb pa
    exact poly_union (tests_pull eq e) (op e ha pa) pb

theorem poly_filter (eq : TestsEq c A) (p : ∀ i, A i → Prop)
    [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
        Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => (s i).filter (p i)) := by
  refine poly_fold_set (fun i u => u.filter (p i))
    (fun i b a => if p i a then insert a b else b)
    ls (by simpa using poly_empty c A) ?_ (by intros; simp [filter_insert]) ?_
  · obtain ⟨k,hk⟩ := poly_len ls
    exact ⟨k,fun i u h => (len_set_mono (Subset.trans (filter_subset (p i) u) h)).trans (hk i)⟩
  · intro J d r b a e ha pb pa
    exact poly_if (op e ha pa) (poly_insert (tests_pull eq e) pa pb) pb

theorem poly_product {v : ∀ i, Finset (B i)} (a : TestsEq c A) (b : TestsEq c B)
    (ls : Poly c s) (lt : Poly c v) :
    Poly c (fun i => (s i).product (v i)) := by
  have eq : TestsEq c (fun i => A i × B i) := tests_pair a b
  refine poly_congr (poly_biUnion eq (fun i x => (v i).image (fun y => (x,y))) ls
    ?_) (fun i => ?_)
  · intro J d r x e _ px
    refine poly_image (B:=fun j => A (r j) × B (r j)) (fun v l h => eq (ext_trans e v) l h) (fun j y => (x j,y)) (poly_pull lt e) ?_
    intro K z q y u _ py
    exact poly_pair (poly_pull px u) py
  · ext ⟨x,y⟩
    simp

end Lax610153Proofs
