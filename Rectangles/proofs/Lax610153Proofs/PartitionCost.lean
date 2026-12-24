import Lax610153Proofs.CornerSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions

private theorem corner_occupied {P : Region} {p : Point} {b : Bool}
    (hz : (p, b) ∈ corners P) : ∃ r u, quadrant P p r u := by
  by_contra no
  have empty (r u : Bool) : ¬ quadrant P p r u := fun h => no ⟨r, u, h⟩
  simp [corners, empty] at hz

private theorem diagonal_top {P : Region} {p : Point} (hz : (p, true) ∈ corners P) :
    quadrant P p true true ∨ quadrant P p false true := by
  simp only [corners, Set.mem_ofPred_eq,
    Bool.true_eq_false, false_and, false_or] at hz
  tauto

private theorem diagonal_bottom {P : Region} {p : Point} (hz : (p, true) ∈ corners P) :
    quadrant P p true false ∨ quadrant P p false false := by
  simp only [corners, Set.mem_ofPred_eq,
    Bool.true_eq_false, false_and, false_or] at hz
  tauto

/-- A diagonal double incidence puts one of its charges in each half.
An ordinary incidence uses any upper occupied quadrant if possible. -/
private theorem corner_slot {P : Region} {p : Point} {b : Bool}
    (hz : (p, b) ∈ corners P) :
    ∃ q : Bool × Bool, quadrant P p q.1 q.2 ∧
      (b = true → q.2 = false) ∧
      (b = false → (quadrant P p true true ∨ quadrant P p false true) → q.2 = true) := by
  cases b
  · by_cases upper : quadrant P p true true ∨ quadrant P p false true
    · rcases upper with ur | ul
      · exact ⟨(true, true), ur, by simp, fun _ _ => rfl⟩
      · exact ⟨(false, true), ul, by simp, fun _ _ => rfl⟩
    · obtain ⟨r, u, hu⟩ := corner_occupied hz
      exact ⟨(r, u), hu, by simp, fun _ claimed => (upper claimed).elim⟩
  · rcases diagonal_bottom hz with lr | ll
    · exact ⟨(true, false), lr, fun _ => rfl, by simp⟩
    · exact ⟨(false, false), ll, fun _ => rfl, by simp⟩

private theorem same_occupied_region {P Q : Region} (regP : IsRegion P) (regQ : IsRegion Q)
    (apart : Disjoint (interior P) (interior Q)) {p : Point} {r u : Bool}
    (pOcc : quadrant P p r u) (qOcc : quadrant Q p r u) : False := by
  obtain ⟨a, aPos, nearP⟩ := quadrant_local regP p r u
  obtain ⟨b, bPos, nearQ⟩ := quadrant_local regQ p r u
  obtain ⟨t, ht, close⟩ := exists_between (lt_min aPos bPos)
  have inA : t ∈ Set.Ioo 0 a := ⟨ht, close.trans_le (min_le_left _ _)⟩
  have inB : t ∈ Set.Ioo 0 b := ⟨ht, close.trans_le (min_le_right _ _)⟩
  exact Set.disjoint_left.mp apart
    ((nearP t inA t inA).1.mpr pOcc) ((nearQ t inB t inB).1.mpr qOcc)

/-- Across all children, each grid point contributes at most one
corner incidence per occupied quadrant, even at point contacts. -/
theorem partition_cost_quadrants (J : Finset Region) (reg : ∀ K ∈ J, IsRegion K)
    (apart : (J : Set Region).PairwiseDisjoint interior) (X Y : Finset ℝ)
    (support : ∀ K ∈ J, ∀ z ∈ corners K, z.1.1 ∈ X ∧ z.1.2 ∈ Y) :
    ∑ K ∈ J, sides K ≤ 4 * X.card * Y.card := by
  classical
  let cornersOf (K : Region) : Finset (Point × Bool) :=
    if hk : K ∈ J then (corners_finite (reg K hk)).toFinset else ∅
  let F := J.sigma cornersOf
  have member (a : Σ _ : Region, Point × Bool) (ha : a ∈ F) :
      a.1 ∈ J ∧ a.2 ∈ corners a.1 := by
    obtain ⟨hJ, hc⟩ := Finset.mem_sigma.mp ha
    rw [show cornersOf a.1 = (corners_finite (reg a.1 hJ)).toFinset from dif_pos hJ] at hc
    exact ⟨hJ, (corners_finite (reg a.1 hJ)).mem_toFinset.mp hc⟩
  have choices (a : Σ _ : Region, Point × Bool) (ha : a ∈ F) :=
    corner_slot (member a ha).2
  choose! q occupied lower upper using choices
  let key (a : Σ _ : Region, Point × Bool) := (a.2.1, q a)
  let grid := (X ×ˢ Y) ×ˢ (Finset.univ : Finset (Bool × Bool))
  have incl : F.image key ⊆ grid := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have data := member a ha
    obtain ⟨xx, yy⟩ := support a.1 data.1 a.2 data.2
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨xx, yy⟩, Finset.mem_univ _⟩
  have inj : Set.InjOn key (F : Set (Σ _ : Region, Point × Bool)) := by
    rintro ⟨P, p, b⟩ ha ⟨Q, p', b'⟩ hb eq
    have point : p = p' := congrArg Prod.fst eq
    subst p'
    have slots : q ⟨P, p, b⟩ = q ⟨Q, p, b'⟩ := congrArg Prod.snd eq
    have hP := (member ⟨P, p, b⟩ ha).1
    have hQ := (member ⟨Q, p, b'⟩ hb).1
    have same : P = Q := by
      by_contra ne
      have qOcc := occupied ⟨Q, p, b'⟩ hb
      rw [← slots] at qOcc
      exact same_occupied_region (reg P hP) (reg Q hQ) (apart hP hQ ne)
        (occupied ⟨P, p, b⟩ ha) qOcc
    subst Q
    have tags : b = b' := by
      cases b <;> cases b'
      · rfl
      · have up := upper ⟨P, p, false⟩ ha rfl (diagonal_top (member ⟨P, p, true⟩ hb).2)
        have down := lower ⟨P, p, true⟩ hb rfl
        exact Bool.noConfusion (up.symm.trans ((congrArg Prod.snd slots).trans down))
      · have down := lower ⟨P, p, true⟩ ha rfl
        have up := upper ⟨P, p, false⟩ hb rfl (diagonal_top (member ⟨P, p, true⟩ ha).2)
        exact Bool.noConfusion (down.symm.trans ((congrArg Prod.snd slots).trans up))
      · rfl
    subst b'
    rfl
  have total : F.card = ∑ K ∈ J, sides K := by
    rw [show F = J.sigma cornersOf from rfl, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro K hK
    rw [show cornersOf K = (corners_finite (reg K hK)).toFinset from dif_pos hK]
    exact (Set.ncard_eq_toFinset_card _ (corners_finite (reg K hK))).symm
  rw [← total, ← Finset.card_image_of_injOn inj]
  calc
    _ ≤ grid.card := Finset.card_le_card incl
    _ = _ := by simp [grid, Finset.card_product, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The total side cost of the partition depends only on its supporting
axes. The bound does not require the tiles to be disks. -/
theorem partition_cost (J : Finset Region) (reg : ∀ K ∈ J, IsRegion K)
    (apart : (J : Set Region).PairwiseDisjoint interior) (X Y : Finset ℝ)
    (support : ∀ K ∈ J, ∀ z ∈ corners K, z.1.1 ∈ X ∧ z.1.2 ∈ Y) :
    ∑ K ∈ J, sides K ≤ 8 * X.card * Y.card :=
  (partition_cost_quadrants J reg apart X Y support).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end Lax610153Proofs
