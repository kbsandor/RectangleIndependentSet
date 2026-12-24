import Lax610153Proofs.SetOps
import Lax610153Proofs.Budget

namespace Lax610153Proofs

open Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.DynamicProgram Lax610153.Tabulation
open Finset

variable {I : Type} {c : Ctx I} {n : I → ℕ} {D : ∀ i, Descriptions (n i)}

theorem poly_states (pd : Poly c D) : Poly c (fun i => states (D i)) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have image := poly_image eq (fun _ p => p.1) pd (fun _ _ p => poly_fst p)
  exact poly_filter eq (fun _ X => X ≠ ∅) image
    (fun ext _ fam => poly_not (eq ext fam (poly_empty _ _)))

theorem poly_cost {X : ∀ i, Family (n i)} (pd : Poly c D) (x : Poly c X) :
    Poly c (fun i => cost (D i) (X i)) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have pairEq : TestsEq c (fun i => Family (n i) × ℕ) :=
    tests_pair (c := c) (A := fun i => Family (n i)) (B := fun _ => ℕ) eq (@tests_nat I c)
  have filter := poly_filter pairEq (fun i p => p.1 = X i) pd
    (fun ext _ p => eq ext (poly_fst p) (poly_pull x ext))
  have values : Poly c (fun i => costs (D i) (X i)) := by
    unfold costs
    exact poly_image (B := fun _ => ℕ) (@tests_nat I c) (fun _ p => p.2) filter
      (fun _ _ p => poly_snd p)
  refine poly_cases (poly_ne_zero (poly_card values)) ?_ ?_
  · intro J d r ext guard
    have nonempty (j : J) : (costs (D (r j)) (X (r j))).Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero (guard j))
    refine poly_congr (poly_minimum (poly_pull values ext) nonempty) (fun j => ?_)
    simp [cost, nonempty j]
  · intro J d r _ guard
    refine poly_congr (poly_const d 0) (fun j => ?_)
    have empty : costs (D (r j)) (X (r j)) = ∅ := card_eq_zero.mp (not_not.mp (guard j))
    simp [cost, empty]

private theorem advance_eq {n : ℕ} (D : Descriptions n) (k W : ℕ) :
    insert ∅ (((states D).biUnion fun X => (generate D k W).image (insert X)).filter
      (fun C => (∑ X ∈ C, cost D X) ≤ W)) = generate D (k+1) W := by
  ext C
  rw [mem_insert,mem_filter,generate_spec]
  constructor
  · rintro (rfl | ⟨mem, sum⟩)
    · simp
    · obtain ⟨X,hX,source⟩ := mem_biUnion.mp mem
      obtain ⟨S,hS,rfl⟩ := mem_image.mp source
      obtain ⟨sub, small, _⟩ := (generate_spec D _ _ _).mp hS
      exact ⟨insert_subset hX sub, (card_insert_le _ _).trans (Nat.succ_le_succ small), sum⟩
  · rintro ⟨sub, small, sum⟩
    by_cases empty : C = ∅
    · exact Or.inl empty
    · obtain ⟨X,hX⟩ := nonempty_iff_ne_empty.mpr empty
      let S := C.erase X
      have reconstruct : insert X S = C := insert_erase hX
      have smaller : S.card ≤ k := by
        have := card_erase_add_one hX
        change (C.erase X).card ≤ k
        omega
      have hS : S ∈ generate D k W := by
        apply (generate_spec D _ _ _).mpr
        exact ⟨(erase_subset X C).trans sub, smaller,
          (sum_le_sum_of_subset_of_nonneg (erase_subset X C) (fun _ _ _ => Nat.zero_le _)).trans sum⟩
      exact Or.inr ⟨mem_biUnion.mpr ⟨X,sub hX,mem_image.mpr ⟨S,hS,reconstruct⟩⟩,sum⟩

/-- Compute the families with budget at most the supplied width. -/
theorem poly_generate {W : I → ℕ} (pd : Poly c D) (pw : Poly c W)
    (size : Bdd c.base (fun i => (generate (D i) (states (D i)).card (W i)).card)) :
    Poly c (fun i => generate (D i) (states (D i)).card (W i)) := by
  have ps := poly_states pd
  have byCard := poly_card ps
  have families : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have groups : TestsEq c (fun i => Finset (Family (n i))) :=
    tests_set (c := c) (A := fun i => Family (n i)) families
  refine poly_iter (fun i k => generate (D i) k (W i)) byCard
    (poly_singleton (poly_empty c (fun i => Family (n i)))) ?_ ?_
  · obtain ⟨k,hk⟩ := poly_len ps
    obtain ⟨b,hb⟩ := bd_add (bd_const c 1) (bd_mul size (bd_add (bd_const c 1) (bd_pow c k)))
    refine ⟨b, fun i j hj => ?_⟩
    have sub : generate (D i) j (W i) ⊆ generate (D i) (states (D i)).card (W i) := by
      intro S hS
      obtain ⟨inside, count, budget⟩ := (generate_spec (D i) _ _ _).mp hS
      exact (generate_spec (D i) _ _ _).mpr ⟨inside, count.trans hj, budget⟩
    have inside : ∀ S ∈ generate (D i) j (W i), len S ≤ c.base i ^ k :=
      fun S hS => (len_set_mono ((generate_spec (D i) _ _ _).mp hS).1).trans (hk i)
    exact (len_set_bound inside).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) 1).trans (hb i))
  · intro J d r u ext _ _ old
    have groupEq : TestsEq d (fun j => Finset (Family (n (r j)))) :=
      tests_pull (A := fun i => Finset (Family (n i))) groups ext
    have next := poly_biUnion groupEq
      (fun j X => (generate (D (r j)) (u j) (W (r j))).image (insert X))
      (poly_pull ps ext) (by
        intro K e p X ex _ px
        have groupEq' : TestsEq e (fun k => Finset (Family (n (r (p k))))) :=
          tests_pull (A := fun j => Finset (Family (n (r j)))) groupEq ex
        refine poly_image groupEq' (fun k S => insert (X k) S) (poly_pull old ex) ?_
        intro L z q S ee _ prev
        exact poly_insert
          (tests_pull (A := fun i => Family (n i)) families (ext_trans ext (ext_trans ex ee)))
          (poly_pull px ee) prev)
    have filtered := poly_filter groupEq (fun j S => (∑ X ∈ S, cost (D (r j)) X) ≤ W (r j))
      next (by
        intro K e p S ex _ set
        have ambient : Ext c e (fun k => r (p k)) := ext_trans ext ex
        have total := poly_sum (fun k X => cost (D (r (p k))) X) set (by
          intro L z q X ee _ value
          have all : Ext c z (fun l => r (p (q l))) :=
            ext_trans (r := fun k => r (p k)) (s := q) ambient ee
          have table : Poly z (fun l => D (r (p (q l)))) := poly_pull pd all
          exact poly_cost (n := fun l => n (r (p (q l)))) table value)
        exact poly_le total (poly_pull pw ambient))
    exact poly_congr (poly_insert groupEq (poly_empty d (fun j => Family (n (r j)))) filtered)
      (fun j => advance_eq (D (r j)) (u j) (W (r j)))

end Lax610153Proofs
