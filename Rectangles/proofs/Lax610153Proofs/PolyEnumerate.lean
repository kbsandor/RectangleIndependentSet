import Lax610153Proofs.PolyGrid
import Lax610153Proofs.RecordFields
import Lax610153Proofs.CodeGrowth
import Lax610153Proofs.SetOps

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.CellGrid Lax610153.GridDescriptions Lax610153.Ranking

variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}

private theorem tests_symbol (c : Ctx I) : TestsEq c (fun _ => Site × ℤ) :=
  tests_pair (A := fun _ : I => Site) (B := fun _ : I => ℤ) (tests_site c) (tests_int c)

private theorem tests_code (c : Ctx I) : TestsEq c (fun _ => Code) :=
  tests_set (A := fun _ : I => Site × ℤ) (tests_symbol c)

private theorem tests_description (c : Ctx I) (n : I → ℕ) :
    TestsEq c (fun i => Family (n i) × ℕ) :=
  tests_pair (A := fun i => Family (n i)) (B := fun _ : I => ℕ)
    (tests_set (A := fun i => Fin (n i)) (tests_fin c n)) (tests_nat c)

private theorem code_subset (n j : ℕ) {C : Code} (mem : C ∈ codes n j) : C ⊆ alphabet n := by
  induction j generalizing C with
  | zero =>
    have empty : C = ∅ := by simpa [codes] using mem
    simp [empty]
  | succ j ih =>
    rw [codes] at mem
    rcases Finset.mem_insert.mp mem with rfl | ha
    · simp
    · obtain ⟨e,he,inside⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp inside
      exact Finset.insert_subset_iff.mpr ⟨he,ih hD⟩

private theorem code_card_bounded {n j W : ℕ} (large : 2 ≤ n) (range : j ≤ W) :
    (codes n j).card ≤ (n^W)^12 := by
  have pos : 0 < n^12 := Nat.pow_pos (by omega)
  calc
    _ ≤ ((alphabet n).card + 1)^j := codes_card n j
    _ ≤ (n^12)^j := Nat.pow_le_pow_left (alphabet_card n large) _
    _ ≤ (n^12)^W := Nat.pow_le_pow_right pos range
    _ = (n^W)^12 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 12 W]

theorem poly_codes (pn : Poly c n) (pw : Poly c W)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => codes (n i) (W i)) := by
  have initial : Poly c (fun i => codes (n i) 0) :=
    poly_singleton (poly_empty c (fun _ => Site × ℤ))
  refine poly_iter (fun i j => codes (n i) j) pw initial ?_ ?_
  · obtain ⟨k,hk⟩ := size
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1)
      (bd_mul (bd_pow c (k*12)) (bd_add (bd_const c 1) (poly_len (poly_alphabet pn))))
    refine ⟨l,fun i j hj => ?_⟩
    have cap : (codes (n i) j).card ≤ (c.base i)^(k*12) := by
      rw [pow_mul]
      exact (code_card_bounded (large i) hj).trans (Nat.pow_le_pow_left (hk i) _)
    have widths : ∀ D ∈ codes (n i) j, len D ≤ len (alphabet (n i)) :=
      fun D hd => len_set_mono (code_subset _ _ hd)
    apply (len_set_bound widths).trans
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1).trans (hl i)
  · intro J d r u ext _ _ prev
    have next : Poly d (fun j => (alphabet (n (r j))).biUnion
        fun e => (codes (n (r j)) (u j)).image (insert e)) := by
      refine poly_biUnion (tests_code d) (fun j e => (codes (n (r j)) (u j)).image (insert e))
        (poly_alphabet (poly_pull pn ext)) ?_
      intro K z v e outer _ entry
      refine poly_image (tests_code z) (fun j D => insert (e j) D) (poly_pull prev outer) ?_
      intro L t w D inner _ code
      exact poly_insert (tests_symbol t) (poly_pull entry inner) code
    exact poly_insert (tests_code d) (poly_empty d (fun _ => Site × ℤ)) next

theorem poly_contained {U : I → Finset Site} (pn : Poly c n) (pr : Access c R) (h : Poly c U) :
    Poly c (fun i => contained (R i) (U i)) := by
  refine poly_filter (tests_fin c n) (fun i a => halo (n i) (R i a) ⊆ U i) (poly_univ pn) ?_
  intro J d r a ext _ item
  have fields := poly_box_fields (pr ext item)
  have haloEval := poly_halo (poly_pull pn ext) (poly_fst fields) (poly_fst (poly_snd fields))
    (poly_fst (poly_snd (poly_snd fields))) (poly_snd (poly_snd (poly_snd fields)))
  exact poly_subset (tests_site d) haloEval (poly_pull h ext)

theorem poly_describe {D : I → Code} (pn : Poly c n) (pr : Access c R) (h : Poly c D) :
    Poly c (fun i => describe (R i) (D i)) := by
  have dec := poly_decode pn h
  exact poly_pair (poly_contained pn pr dec) (poly_count pn dec)

theorem poly_atCost (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => atCost (R i) (W i)) := by
  have mapped := poly_image (tests_description c n) (fun i D => describe (R i) D)
    (poly_codes pn pw large size)
    (fun ext _ h => poly_describe (poly_pull pn ext) (fun inner a => pr (ext_trans ext inner) a) h)
  refine poly_filter (tests_description c n) (fun i e => e.1 ≠ ∅ ∧ e.2 = W i) mapped ?_
  intro J d r a ext _ item
  have testFamily : TestsEq d (fun j => Family (n (r j))) :=
    tests_set (A := fun j => Fin (n (r j))) (tests_fin d (fun j => n (r j)))
  have empty := poly_empty d (fun j => Fin (n (r j)))
  have isEmpty := testFamily (ext_refl d) (poly_fst item) empty
  exact poly_and (poly_not isEmpty) (poly_eq (poly_snd item) (poly_pull pw ext))

theorem poly_enumerate (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => enumerate (R i) (W i)) := by
  refine poly_biUnion (tests_description c n) (fun i j => atCost (R i) j)
    (poly_range (poly_next pw)) ?_
  intro J d r u ext mem item
  have bound : Bdd d.base (fun j => n (r j) ^ u j) := by
    apply bd_mono (bd_pull size ext)
    intro j
    have range := Finset.mem_range.mp (mem j)
    exact Nat.pow_le_pow_right (by have := large (r j); omega) (by omega)
  exact poly_atCost (poly_pull pn ext) item (fun inner a => pr (ext_trans ext inner) a) (fun j => large (r j)) bound

end Lax610153Proofs
