import Lax610153Proofs.PolyBest
import Lax610153Proofs.PolyCompat
import Lax610153Proofs.Tabulation

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.Tabulation Lax263307.WeightedIndependentSet

variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {w : ∀ i, Fin (n i) → ℚ} {D : ∀ i, Descriptions (n i)}

/-- Construct a row's candidates using only indices, geometry and the
previously selected families. This stage never reads a weight. -/
theorem poly_entry_choices {X : ∀ i, Family (n i)} {T : ∀ i, Table (n i)}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pt : Poly c T) (px : Poly c X) :
    Poly c (fun i => (X i).image (fun j => {j}) ∪
      ((generate (D i) (states (D i)).card (W i)).filter
        (Admissible (D i) (W i) (graph (R i)) (X i))).image
        (fun C => C.biUnion (lookup (T i)))) := by
  have eq : TestsEq c (fun i => Family (n i)) := tests_set (A:=fun i => Fin (n i)) (tests_fin c n)
  apply poly_union eq
  · apply poly_image eq _ px
    intro J d r a _ _ pa
    exact poly_singleton pa
  · apply poly_image eq
    · have e2 : TestsEq c (fun i => Finset (Family (n i))) :=
        tests_set (c:=c) (A:=fun i => Family (n i)) eq
      apply poly_filter e2 _ gen
      intro J d r a e _ pa
      exact poly_admissible (poly_pull pd e) (poly_pull pw e) (fun f x => pr (ext_trans e f) x)
        (poly_pull px e) pa
    · intro J d r S e _ ps
      apply poly_biUnion (tests_fin d (fun j => n (r j))) _ ps
      intro K z u a g _ pa
      exact poly_lookup (poly_pull pt (ext_trans e g)) pa

theorem poly_entry {X : ∀ i, Family (n i)} {T : ∀ i, Table (n i)}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pt : Poly c T) (px : Poly c X)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => entry (D i) (W i) (graph (R i)) (w i) (T i) (X i)) := by
  unfold entry
  exact poly_best (w:=w) (poly_entry_choices pd pw pr gen pt px) cmp

theorem len_table {m : ℕ} (F : Descriptions m) (B : ℕ) (A : Fin m → Box ℕ)
    (v : Fin m → ℚ) (k : ℕ) :
    len (table F B (graph A) v k) ≤
      1 + (states F).card * (1 + (1 + len (univ : Family m) + len (univ : Family m))) := by
  have sub : table F B (graph A) v k ⊆
      (states F).image (fun X => (X,solve F B (graph A) v X)) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,_,rfl⟩ := (table_spec F B (graph A) v k X Y).mp h
    exact mem_image_of_mem _ hx
  have card := (card_le_card sub).trans card_image_le
  refine (len_set_bound (m := 1 + len (univ : Family m) + len (univ : Family m)) ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _)
  rintro ⟨X,Y⟩ _
  exact Nat.add_le_add (Nat.add_le_add_left (len_set_mono (subset_univ X)) _)
    (len_set_mono (subset_univ Y))

theorem poly_table {m : I → ℕ}
    (pn : Poly c n) (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pm : Poly c m)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => table (D i) (W i) (graph (R i)) (w i) (m i)) := by
  have ps := poly_states pd
  refine poly_iter (fun i => table (D i) (W i) (graph (R i)) (w i)) pm ?_ ?_ ?_
  · simp only [table]
    exact poly_empty c _
  · have b := poly_len (poly_univ pn)
    have a := bd_const c 1
    obtain ⟨k,h⟩ := bd_add a (bd_mul (poly_card_bound ps) (bd_add a (bd_add (bd_add a b) b)))
    exact ⟨k, fun i j _ => (len_table _ _ _ _ j).trans (h i)⟩
  · intro J d r u e _ pu pt
    have eq : TestsEq d (fun j => Family (n (r j))) :=
      tests_set (A := fun j => Fin (n (r j))) (tests_fin d (fun j => n (r j)))
    have ee : TestsEq d (fun j => Family (n (r j)) × Family (n (r j))) :=
      tests_pair (c:=d) (A:=fun j => Family (n (r j))) (B:=fun j => Family (n (r j))) eq eq
    simp only [table]
    apply poly_union ee pt
    apply poly_image ee
    · apply poly_filter eq _ (poly_pull ps e)
      intro K z q a g _ pa
      exact poly_eq (poly_card pa) (poly_next (poly_pull pu g))
    · intro K z q a g _ pa
      have h := ext_trans e g
      refine poly_pair pa (poly_entry (poly_pull pd h) (poly_pull pw h) ?_
        (poly_pull gen h) (poly_pull pt g) pa ?_)
      · exact fun t x => pr (ext_trans e (ext_trans g t)) x
      · exact fun t x y => cmp (ext_trans e (ext_trans g t)) x y

theorem poly_dp (pn : Poly c n) (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (branch : ∀ i, W i ≤ n i)
    (size : Bdd c.base (fun i => (generate (D i) (states (D i)).card (W i)).card))
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => run (D i) (W i) (graph (R i)) (w i)) := by
  have gen := poly_generate pd pw size
  have tableOk := poly_table (w:=w) (R:=R) pn pd pw pr gen (poly_pred pn) cmp
  exact poly_congr (poly_entry (w:=w) (R:=R) pd pw pr gen tableOk (poly_univ pn) cmp)
    (fun i => by rw [run, if_neg (not_lt.mpr (branch i))])

end Lax610153Proofs
