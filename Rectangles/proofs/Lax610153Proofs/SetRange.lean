import Lax610153Proofs.SetFold
import Lax610153Proofs.PolyNat
import Lax610153Proofs.MemberBound
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

variable {I : Type} {c : Ctx I} {n : I → ℕ}

theorem poly_range (h : Poly c n) : Poly c (fun i => Finset.range (n i)) := by
  have count := poly_nat_bound h
  have bound := bd_add (bd_const c 1)
    (bd_mul count (bd_add (bd_mul (bd_const c 2) count) (bd_const c 2)))
  refine poly_iter (fun _ j => Finset.range j) h (poly_empty c (fun _ => ℕ)) ?_ ?_
  · obtain ⟨k,hk⟩ := bound
    refine ⟨k, fun i j hj => ?_⟩
    have fits : ∀ a ∈ Finset.range j, len a ≤ 2*n i+1 := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [len_nat]
      omega
    apply (len_set_bound fits).trans
    rw [Finset.card_range]
    exact (Nat.add_le_add_left (Nat.mul_le_mul hj (by omega)) 1).trans (hk i)
  · intro J d r u _ _ index old
    have fresh (j : J) : u j ∉ Finset.range (u j) := by simp
    refine poly_congr (poly_insert_new index old fresh) (fun j => ?_)
    ext a
    simp only [Finset.mem_insert, Finset.mem_range]
    omega

private theorem map_code {U V : Type} [Data U] [Data V] {l : List U} {t : T} {f : U → V}
    (enc : seqCode l t) (encode : ∀ x ∈ l, ∀ a, Rep x a → Rep (f x) a) :
    seqCode (l.map f) t := by
  induction l generalizing t with
  | nil => exact enc
  | cons x xs ih =>
    obtain ⟨a,b,ra,rb,rfl⟩ := enc
    exact ⟨a,b,encode x (by simp) a ra,ih rb (fun y hy => encode y (by simp [hy])),rfl⟩

theorem poly_univ (h : Poly c n) :
    Poly c (fun i => (Finset.univ : Finset (Fin (n i)))) := by
  refine poly_change (poly_range h) ?_
  rintro i t ⟨l,nodup,items,enc⟩
  by_cases empty : n i = 0
  · have nil : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have lt := Finset.mem_range.mp ((items a).mp ha)
      omega
    subst l
    refine ⟨[], List.nodup_nil, ?_, enc⟩
    intro a
    have ha := a.isLt
    omega
  · let cast (a : ℕ) : Fin (n i) :=
      if ha : a < n i then ⟨a,ha⟩ else ⟨0,Nat.pos_of_ne_zero empty⟩
    have lt (a : ℕ) (ha : a ∈ l) := Finset.mem_range.mp ((items a).mp ha)
    have value (a : ℕ) (ha : a ∈ l) : (cast a).val = a := by simp [cast,lt a ha]
    refine ⟨l.map cast, List.Nodup.map_on ?_ nodup, ?_, map_code enc ?_⟩
    · intro x hx y hy eq
      simpa only [value x hx,value y hy] using congrArg Fin.val eq
    · intro a
      simp only [Finset.mem_univ, iff_true]
      have ha : a.val ∈ l := (items a.val).mpr (Finset.mem_range.mpr a.isLt)
      exact List.mem_map.mpr ⟨a.val,ha,Fin.ext (value a.val ha)⟩
    · intro a ha x hx
      change unary (cast a).val = x
      rw [value a ha]
      exact hx

variable {A : I → Type} [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {s : ∀ i, Finset (A i)}

theorem poly_card (h : Poly c s) : Poly c (fun i => (s i).card) := by
  classical
  refine poly_fold_set (fun _ u => u.card) (fun _ b _ => b+1) h
    (poly_const c 0) ?_ ?_ (fun _ _ b _ => poly_next b)
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) (poly_card_bound h)) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)) 1).trans (hk i)
  · intro i u a _ _ fresh
    exact Finset.card_insert_of_notMem fresh

theorem poly_sum (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => ∑ a ∈ s i, f i a) := by
  classical
  obtain ⟨m,hm⟩ := poly_member_bound f ls op
  have sumBound := bd_mul (poly_card_bound ls) (bd_pow c m)
  refine poly_fold_set (fun i u => ∑ a ∈ u, f i a) (fun i b a => b+f i a) ls
    (poly_congr (poly_const c 0) (fun _ => Finset.sum_empty.symm)) ?_ ?_
    (fun ext mem b a => poly_add b (op ext mem a))
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) sumBound) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    have total : (∑ a ∈ u, f i a) ≤ (s i).card * c.base i ^ m := calc
      _ ≤ ∑ _ ∈ u, c.base i ^ m := Finset.sum_le_sum (fun a ha => by
        have small := hm i a (sub ha)
        rw [len_nat] at small
        omega)
      _ = u.card * c.base i ^ m := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 total) 1).trans (hk i)
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,Nat.add_comm]

private def minCode (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.min' h + 1 else 0

theorem poly_minimum {s : I → Finset ℕ} (ls : Poly c s) (h : ∀ i, (s i).Nonempty) :
    Poly c (fun i => (s i).min' (h i)) := by
  have fold : Poly c (fun i => minCode (s i)) := by
    refine poly_fold_set (fun _ u => minCode u)
      (fun _ old a => if old ≠ 0 then min old (a+1) else a+1) ls
      (poly_congr (poly_const c 0) (fun _ => by simp [minCode])) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := bd_add (poly_len ls) (bd_const c 2)
      refine ⟨k, fun i u sub => ?_⟩
      by_cases nonempty : u.Nonempty
      · have mem := len_set_member (sub (Finset.min'_mem u nonempty))
        simp only [minCode,dif_pos nonempty,len_nat] at *
        have bound := hk i
        omega
      · simp only [minCode,dif_neg nonempty,len_nat]
        exact (by omega : 2 * 0 + 1 ≤ len (s i) + 2).trans (hk i)
    · intro i u a _ _ _
      have nonempty : (insert a u).Nonempty := ⟨a,Finset.mem_insert_self a u⟩
      by_cases nu : u.Nonempty
      · simp only [minCode,dif_pos nonempty,dif_pos nu,Finset.min'_insert a u nu,
          Nat.add_one_ne_zero,ne_eq,not_false_eq_true,if_true]
        rw [Nat.succ_min_succ,min_comm]
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nu
        subst u
        simp [minCode,Finset.min'_singleton]
    · intro J d r b a _ _ old curr
      have next := poly_next curr
      exact poly_if (poly_ne_zero old) (poly_min old next) next
  refine poly_congr (poly_pred fold) (fun i => ?_)
  simp [minCode,h i]

end Lax610153Proofs
