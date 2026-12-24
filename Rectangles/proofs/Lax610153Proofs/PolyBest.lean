import Lax610153Proofs.BestOrder
import Lax610153Proofs.SetOps
import Lax610153Proofs.Finite

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions Lax610153.DynamicProgram
open Lax263307.WeightedIndependentSet

private theorem best_poly_sorted_lt {I : Type} {c : Ctx I} {n : I → ℕ}
    {a b : ∀ i, Family (n i)} (x : Poly c a) (y : Poly c b) :
    Poly c (fun i => decide ((a i).sort (· ≤ ·) < (b i).sort (· ≤ ·))) := by
  classical
  let span (i : I) := a i ∪ b i
  let before (i : I) (z : Fin (n i)) :=
    ∀ k ∈ span i, k < z → (k ∈ a i ↔ k ∈ b i)
  let pivot (i : I) (z : Fin (n i)) := before i z ∧
    ((z ∈ b i ∧ z ∉ a i ∧ ¬ ∃ k ∈ a i, z < k) ∨
      (z ∈ a i ∧ z ∉ b i ∧ ∃ k ∈ b i, z < k))
  have spanP : Poly c span := poly_union (tests_fin c n) x y
  have search : Poly c (fun i => decide (∃ z ∈ span i, pivot i z)) := by
    refine poly_congr (poly_exists pivot spanP ?_) (fun _ => decide_eq_decide.mpr Iff.rfl)
    intro J d r z ext _ hz
    have left := poly_pull x ext
    have right := poly_pull y ext
    have eq : TestsEq d (fun j => Fin (n (r j))) := tests_fin d (fun j => n (r j))
    have earlier : Poly d (fun j => decide (before (r j) (z j))) := by
      refine poly_congr (poly_all (fun j k => k < z j → (k ∈ a (r j) ↔ k ∈ b (r j)))
        (poly_pull spanP ext) ?_) (fun _ => decide_eq_decide.mpr Iff.rfl)
      intro K e r' k ext' _ hk
      have below : Poly e (fun v => decide (k v < z (r' v))) :=
        poly_lt (poly_fin_val hk) (poly_fin_val (poly_pull hz ext'))
      have innerEq : TestsEq e (fun v => Fin (n (r (r' v)))) := tests_fin e (fun v => n (r (r' v)))
      have memA := poly_mem innerEq hk (poly_pull left ext')
      have memB := poly_mem innerEq hk (poly_pull right ext')
      refine poly_decide (poly_or (poly_not below) (poly_iff memA memB)) (fun v => ?_)
      by_cases lt : k v < z (r' v) <;> simp [lt]
    have greaterA : Poly d (fun j => decide (∃ k ∈ a (r j), z j < k)) :=
      poly_congr (poly_exists (fun j k => z j < k) left
        (fun ext' _ hk => poly_lt (poly_fin_val (poly_pull hz ext')) (poly_fin_val hk))) (fun _ => decide_eq_decide.mpr Iff.rfl)
    have greaterB : Poly d (fun j => decide (∃ k ∈ b (r j), z j < k)) :=
      poly_congr (poly_exists (fun j k => z j < k) right
        (fun ext' _ hk => poly_lt (poly_fin_val (poly_pull hz ext')) (poly_fin_val hk))) (fun _ => decide_eq_decide.mpr Iff.rfl)
    have memA := poly_mem eq hz left
    have memB := poly_mem eq hz right
    exact poly_and earlier (poly_or (poly_and memB (poly_and (poly_not memA) (poly_not greaterA)))
      (poly_and memA (poly_and (poly_not memB) greaterB)))
  refine poly_decide search (fun i => Iff.trans ?_ (sorted_lt_iff (a i) (b i)).symm)
  constructor
  · rintro ⟨z, _, agree, side⟩
    refine ⟨z, fun k hk => ?_, side⟩
    by_cases mem : k ∈ span i
    · exact agree k mem hk
    · have absent : k ∉ a i ∧ k ∉ b i := by simpa only [span, Finset.mem_union, not_or] using mem
      simp [absent.1, absent.2]
  · rintro ⟨z, agree, side⟩
    have member : z ∈ span i := Finset.mem_union.mpr (side.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1))
    exact ⟨z, member, fun k _ hk => agree k hk, side⟩

/-- Resolve the index tie after a separate weight comparison has
supplied its less-than and equality flags. -/
theorem poly_weight_choice {I : Type} {c : Ctx I} {n : I → ℕ}
    {a b : ∀ i, Family (n i)} {less equal : I → Bool}
    (x : Poly c a) (y : Poly c b) (hl : Poly c less) (he : Poly c equal) :
    Poly c (fun i => if less i = true ∨
        (equal i = true ∧ (a i).sort (· ≤ ·) < (b i).sort (· ≤ ·))
      then b i else a i) := by
  have lt : Poly c (fun i => decide (less i = true)) :=
    poly_congr hl (fun i => by cases less i <;> rfl)
  have eq : Poly c (fun i => decide (equal i = true)) :=
    poly_congr he (fun i => by cases equal i <;> rfl)
  exact poly_if (poly_or lt (poly_and eq (best_poly_sorted_lt x y))) y x

/-- Given a uniform weight comparison, compare the exact keys of the finite search. -/
theorem poly_key_lt {I : Type} {c : Ctx I} {n : I → ℕ} {w : ∀ i, Fin (n i) → ℚ}
    {a b : ∀ i, Family (n i)} (x : Poly c a) (y : Poly c b)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => decide (key (w i) (a i) < key (w i) (b i))) := by
  have lt := cmp (ext_refl c) x y
  have gt := cmp (ext_refl c) y x
  have equal : Poly c (fun i => decide (weight (w i) (a i) = weight (w i) (b i))) := by
    refine poly_decide (poly_and (poly_not lt) (poly_not gt)) (fun i => ?_)
    constructor
    · exact fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)
    · intro h
      simp [h]
  exact poly_decide (poly_or lt (poly_and equal (best_poly_sorted_lt x y)))
    (fun i => by simp only [key, Prod.Lex.toLex_lt_toLex, id_eq])

theorem poly_best {I : Type} {c : Ctx I} {n : I → ℕ} {F : ∀ i, Finset (Family (n i))}
    {w : ∀ i, Fin (n i) → ℚ} (ls : Poly c F)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => best (w i) (F i)) := by
  let state (i : I) (S : Finset (Family (n i))) := (decide S.Nonempty, best (w i) S)
  let next (i : I) (b : Bool × Family (n i)) (a : Family (n i)) :=
    (true, if b.1 = true then if key (w i) b.2 < key (w i) a then a else b.2 else a)
  suffices result : Poly c (fun i => state i (F i)) from poly_snd result
  refine poly_fold_set state next ls ?_ ?_ ?_ ?_
  · exact poly_congr (poly_pair (poly_bool c false) (poly_empty c (fun i => Fin (n i))))
      (fun i => by simp [state, best])
  · obtain ⟨k, bound⟩ := bd_add (poly_len ls) (bd_const c 5)
    refine ⟨k, fun i S sub => le_trans ?_ (bound i)⟩
    have small : len (best (w i) S) ≤ len (F i) + 1 := by
      by_cases ne : S.Nonempty
      · exact (len_set_member (sub (best_spec (w i) ne).1)).trans (Nat.le_add_right _ _)
      · have emptyBest : best (w i) S = ∅ := dif_neg ne
        rw [emptyBest]
        change 1 ≤ len (F i) + 1
        omega
    rw [len_pair]
    have boolBound := len_bool (decide S.Nonempty)
    change 1 + len (decide S.Nonempty) + len (best (w i) S) ≤ len (F i) + 5
    omega
  · intro i S a _ _ _
    by_cases ne : S.Nonempty
    · simp [state, next, ne, best_insert_nonempty (w i) ne a]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      simp [state, next, best_singleton]
  · intro J d r b a ext _ prev curr
    have isSome : Poly d (fun j => decide ((b j).1 = true)) :=
      poly_congr (poly_fst prev) (fun j => by cases (b j).1 <;> rfl)
    have old : Poly d (fun j => (b j).2) := poly_snd prev
    have preferred : Poly d (fun j => decide (key (w (r j)) (b j).2 < key (w (r j)) (a j))) :=
      poly_key_lt (w := fun j => w (r j)) old curr (fun e p q => cmp (ext_trans ext e) p q)
    have choose : Poly d (fun j => if key (w (r j)) (b j).2 < key (w (r j)) (a j)
        then a j else (b j).2) :=
      poly_if preferred curr old
    exact poly_pair (poly_bool d true) (poly_if isSome choose curr)

end Lax610153Proofs
