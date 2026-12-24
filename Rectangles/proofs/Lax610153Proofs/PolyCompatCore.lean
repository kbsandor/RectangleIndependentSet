import Lax610153.Tabulation
import Lax610153Proofs.SetOps
import Lax610153Proofs.RecordFields

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram Lax610153.Tabulation

variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)] [∀ i, DecidableEq (B i)]

theorem poly_cross_test {s : ∀ i, Finset (A i)} {t : ∀ i, Finset (B i)}
    (p : ∀ i, A i → B i → Prop) [∀ i, DecidableRel (p i)]
    (ls : Poly c s) (lt : Poly c t)
    (test : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)} {b : ∀ j, B (r j)},
      Ext c d r → Poly d a → Poly d b → Poly d (fun j => decide (p (r j) (a j) (b j)))) :
    Poly c (fun i => decide (∀ a ∈ s i, ∀ b ∈ t i, p i a b)) := by
  refine poly_all (fun i a => ∀ b ∈ t i, p i a b) ls ?_
  intro J d r a e _ ha
  refine poly_all (fun j b => p (r j) (a j) b) (poly_pull lt e) ?_
  intro K v q b e' _ hb
  exact test (ext_trans e e') (poly_pull ha e') hb

theorem poly_pairwise {s : ∀ i, Finset (A i)} (eq : TestsEq c A)
    (p : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (p i)] (ls : Poly c s)
    (test : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, A (r j)},
      Ext c d r → Poly d a → Poly d b → Poly d (fun j => decide (p (r j) (a j) (b j)))) :
    Poly c (fun i => decide ((s i : Set (A i)).Pairwise (p i))) := by
  refine poly_decide (poly_cross_test (fun i a b => a ≠ b → p i a b) ls ls ?_)
    (fun _ => Iff.rfl)
  intro J d r a b e ha hb
  refine poly_decide (poly_or (eq e ha hb) (test e ha hb)) ?_
  intro j
  by_cases same : a j = b j <;> simp [same]

variable {n : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {a b : ∀ i, Fin (n i)} {X Y : ∀ i, Family (n i)}

theorem poly_adj (pr : Access c R) (x : Poly c a) (y : Poly c b) :
    Poly c (fun i => decide ((graph (R i)).Adj (a i) (b i))) := by
  have one := poly_box_fields (pr (ext_refl c) x)
  have two := poly_box_fields (pr (ext_refl c) y)
  have xGap := poly_lt (poly_fst (poly_snd one)) (poly_fst two)
  have xBack := poly_lt (poly_fst (poly_snd two)) (poly_fst one)
  have yGap := poly_lt (poly_snd (poly_snd (poly_snd one))) (poly_fst (poly_snd (poly_snd two)))
  have yBack := poly_lt (poly_snd (poly_snd (poly_snd two))) (poly_fst (poly_snd (poly_snd one)))
  have gaps := poly_or xGap (poly_or xBack (poly_or yGap yBack))
  exact poly_decide (poly_and (poly_not (tests_fin c n (ext_refl c) x y)) (poly_not gaps))
    (fun _ => Iff.rfl)

theorem poly_independent (pr : Access c R) (x : Poly c X) :
    Poly c (fun i => decide ((graph (R i)).IsIndepSet (X i))) := by
  have pairwise := poly_pairwise (tests_fin c n) (fun i a b => ¬ (graph (R i)).Adj a b) x (by
    intro J d r a b e ha hb
    exact poly_not (poly_adj (R := fun j => R (r j)) (access_pull (f := R) pr e) ha hb))
  exact poly_congr pairwise (fun _ => decide_eq_decide.mpr Iff.rfl)

theorem poly_compatible (pr : Access c R) (x : Poly c X) (y : Poly c Y) :
    Poly c (fun i => decide (Compatible (graph (R i)) (X i) (Y i))) := by
  have cross := poly_cross_test (fun i a b => ¬ (graph (R i)).Adj a b) x y (by
    intro J d r a b e ha hb
    exact poly_not (poly_adj (R := fun j => R (r j)) (access_pull (f := R) pr e) ha hb))
  refine poly_cases (poly_disjoint (tests_fin c n) x y) ?_ ?_
  · intro J d r e apart
    refine poly_congr (poly_pull cross e) fun j => decide_eq_decide.mpr ?_
    exact ⟨fun h => ⟨apart j,h⟩,fun h => h.2⟩
  · intro J d r _ touch
    exact poly_congr (poly_bool d false) (fun j => by simp [Compatible,touch j])

theorem poly_lookup {T : ∀ i, Table (n i)} (pt : Poly c T) (x : Poly c X) :
    Poly c (fun i => lookup (T i) (X i)) := by
  have finEq : TestsEq c (fun i => Fin (n i)) := tests_fin c n
  have famEq : TestsEq c (fun i => Family (n i)) := tests_set (A := fun i => Fin (n i)) finEq
  have rowEq : TestsEq c (fun i => Family (n i) × Family (n i)) :=
    tests_pair (A := fun i => Family (n i)) (B := fun i => Family (n i)) famEq famEq
  have filtered := poly_filter rowEq (fun i p => p.1 = X i) pt
    (fun e _ hp => famEq e (poly_fst hp) (poly_pull x e))
  exact poly_biUnion finEq (fun _ => Prod.snd) filtered (fun _ _ hp => poly_snd hp)

end Lax610153Proofs
