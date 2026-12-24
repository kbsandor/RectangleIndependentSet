import Lax610153.Records
import Lax610153Proofs.PolyRat
import Lax610153Proofs.SetOps

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Lax610153.Records Lax610153.Ranking

instance : Sized Key where
  exact_size k t h := data_size (a := keyFields k) (t := t) h

variable {I : Type} {c : Ctx I} {a : I → Bool} {q : I → ℚ} {m : I → ℕ}

theorem poly_key_fields {k : I → Key} (h : Poly c k) : Poly c (fun i => keyFields (k i)) :=
  poly_change h fun _ _ v => v

theorem poly_key_start (p : Poly c a) (h : Poly c q) (s : Poly c m) :
    Poly c (fun i => startKey (a i) (q i) (m i)) := by
  have e : Poly c (fun i => decide (a i = true)) := by simpa using p
  exact poly_change (poly_pair h (poly_pair (poly_if e (poly_const c 1) (poly_const c 0)) s))
    (fun _ _ v => v)

theorem poly_key_end (p : Poly c a) (h : Poly c q) (s : Poly c m) :
    Poly c (fun i => endKey (a i) (q i) (m i)) := by
  have e : Poly c (fun i => decide (a i = true)) := by simpa using p
  exact poly_change (poly_pair h (poly_pair (poly_if e (poly_const c 0) (poly_const c 1)) s))
    (fun _ _ v => v)

theorem poly_endpoint_lt {k l : I → Key} (h : Poly c k) (g : Poly c l) :
    Poly c (fun i => decide (k i < l i)) := by
  have a := poly_key_fields h
  have b := poly_key_fields g
  have u := poly_snd a
  have v := poly_snd b
  have w := poly_or (poly_lt (poly_fst u) (poly_fst v))
    (poly_and (poly_eq (poly_fst u) (poly_fst v)) (poly_lt (poly_snd u) (poly_snd v)))
  refine poly_decide (poly_or (poly_rat_lt (poly_fst a) (poly_fst b))
    (poly_and (poly_rat_eq (poly_fst a) (poly_fst b)) w)) ?_
  intro i
  simp only [keyFields,Prod.Lex.lt_iff]

theorem tests_endpoint (c : Ctx I) : TestsEq c (fun _ => Key) := by
  intro J d r x y _ l h
  refine poly_decide (poly_and (poly_not (poly_endpoint_lt l h))
    (poly_not (poly_endpoint_lt h l))) ?_
  intro j
  rw [not_lt,not_lt,and_comm,le_antisymm_iff.symm]

variable {n : I → ℕ} {s : ∀ i, Fin (n i)} {p : ∀ i, Fin (n i) → Interval ℚ}

theorem poly_axisKeys (pn : Poly c n) (pa : Poly c a)
    (lo : Access c (fun i j => (p i j).lo)) (hi : Access c (fun i j => (p i j).hi)) :
    Poly c (fun i => axisKeys (a i) (p i)) := by
  unfold axisKeys
  apply poly_union (tests_endpoint c)
  · apply poly_image (tests_endpoint c) _ (poly_univ pn)
    intro J d r x u _ t
    exact poly_key_start (poly_pull pa u) (lo u t) (poly_fin_val t)
  · apply poly_image (tests_endpoint c) _ (poly_univ pn)
    intro J d r x u _ t
    exact poly_key_end (poly_pull pa u) (hi u t) (poly_fin_val t)

theorem poly_rank {keys : I → Finset Key} {v : I → Key}
    (ps : Poly c keys) (x : Poly c v) :
    Poly c (fun i => rank (keys i) (v i)) := by
  apply poly_card
  apply poly_filter (tests_endpoint c) (fun i y => y < v i) ps
  intro J d r y e _ py
  exact poly_endpoint_lt py (poly_pull x e)

theorem poly_rankAxis (pn : Poly c n) (pa : Poly c a)
    (lo : Access c (fun i j => (p i j).lo)) (hi : Access c (fun i j => (p i j).hi))
    (ps : Poly c s) :
    Poly c (fun i => ((rankAxis (a i) (p i) (s i)).lo,(rankAxis (a i) (p i) (s i)).hi)) := by
  have keys := poly_axisKeys (p := p) pn pa lo hi
  exact poly_pair (poly_rank keys (poly_key_start pa (lo (ext_refl c) ps) (poly_fin_val ps)))
    (poly_rank keys (poly_key_end pa (hi (ext_refl c) ps) (poly_fin_val ps)))

theorem poly_rankBox {R : ∀ i, Fin (n i) → Box ℚ} (pn : Poly c n) (pa : Poly c a)
    (pr : Access c R) : Access c (fun i => rankBox (a i) (R i)) := by
  intro J d r x e px
  have u := poly_pull pn e
  have b := poly_pull pa e
  have hl := poly_rankAxis (p := fun j y => (R (r j) y).x) u b
    (fun v y => poly_fst (poly_box_fields (pr (ext_trans e v) y)))
    (fun v y => poly_fst (poly_snd (poly_box_fields (pr (ext_trans e v) y)))) px
  have hr := poly_rankAxis (p := fun j y => (R (r j) y).y) u b
    (fun v y => poly_fst (poly_snd (poly_snd (poly_box_fields (pr (ext_trans e v) y)))))
    (fun v y => poly_snd (poly_snd (poly_snd (poly_box_fields (pr (ext_trans e v) y))))) px
  exact poly_box (poly_pair (poly_fst hl) (poly_pair (poly_snd hl) hr))

end Lax610153Proofs
