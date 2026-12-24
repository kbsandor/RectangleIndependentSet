import Lax610153.Sectors
import Lax610153Proofs.MixedResults

open scoped BigOperators
open Classical

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

private theorem direction_card (L : Labels) :
    (Finset.univ.filter (MixedAt L)).card = mixed L := by
  classical
  have change_comm (a b : Option ℕ) : changeAt a b = changeAt b a := by
    simp [changeAt, eq_comm]
  calc
    (Finset.univ.filter (MixedAt L)).card =
        ∑ d : Dir, changeAt (horizontal L d) (vertical L d) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : horizontal L d = vertical L d <;> simp [MixedAt, changeAt, h]
    _ = mixed L := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false),
        horizontal, vertical, Bool.false_eq_true, ↓reduceIte, mixed]
      rw [change_comm L.east L.north, change_comm L.west L.south]
      ac_rfl

/-- Counting all mixed tile corners by their tile gives the sum of its four-side label changes. -/
theorem corner_sum (F : Finset (Box ℝ)) (L : Box ℝ → Labels) :
    {z : Box ℝ × Dir | z.1 ∈ F ∧ MixedAt (L z.1) z.2}.ncard =
      ∑ R ∈ F, mixed (L R) := by
  classical
  let C := (F ×ˢ (Finset.univ : Finset Dir)).filter (fun z => MixedAt (L z.1) z.2)
  have coeC : (C : Set (Box ℝ × Dir)) =
      {z : Box ℝ × Dir | z.1 ∈ F ∧ MixedAt (L z.1) z.2} := by
    ext z
    simp [C]
  rw [← coeC, Set.ncard_coe_finset]
  simp only [C, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro R _
  rw [← direction_card (L R), Finset.card_eq_sum_ones, Finset.sum_filter]

/-- With two changes around a four-side cycle, every side has one of the two labels at a change. -/
private theorem two_change_support {L : Labels} (h : mixed L = 2) {a : Dir}
    (ha : MixedAt L a) (d : Dir) :
    horizontal L d ∈ ({horizontal L a, vertical L a} : Set (Option ℕ)) ∧
      vertical L d ∈ ({horizontal L a, vertical L a} : Set (Option ℕ)) := by
  unfold mixed changeAt at h
  split at h <;> split at h <;> split at h <;> split at h <;> try omega
  all_goals
    obtain ⟨ax, ay⟩ := a
    cases ax <;> cases ay <;> simp [MixedAt, horizontal, vertical] at ha
    all_goals
      obtain ⟨dx, dy⟩ := d
      cases dx <;> cases dy
      all_goals simp only [horizontal, vertical, Bool.false_eq_true, ↓reduceIte,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      all_goals grind

/-- A tile with two changes has two mixed corners and uses the two labels at either corner. -/
theorem two_changes {L : Labels} (h : mixed L = 2) :
    ∃ a b : Dir, a ≠ b ∧ (∀ d, MixedAt L d ↔ d = a ∨ d = b) ∧
      (∀ d, horizontal L d ∈ ({horizontal L a, vertical L a} : Set (Option ℕ)) ∧
        vertical L d ∈ ({horizontal L a, vertical L a} : Set (Option ℕ))) := by
  classical
  obtain ⟨a, b, hab, corners⟩ := Finset.card_eq_two.mp ((direction_card L).trans h)
  have classified (d : Dir) : MixedAt L d ↔ d = a ∨ d = b := by
    have := Finset.ext_iff.mp corners d
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using this
  exact ⟨a, b, hab, classified, two_change_support h ((classified a).mpr (Or.inl rfl))⟩

/-- The unordered incident label pair is the same at both mixed corners of a two-change tile. -/
theorem mixed_pair {L : Labels} (h : mixed L = 2) {a b : Dir}
    (ha : MixedAt L a) (hb : MixedAt L b) :
    ({horizontal L a, vertical L a} : Set (Option ℕ)) = {horizontal L b, vertical L b} := by
  apply Set.Subset.antisymm
  · simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using two_change_support h hb a
  · simpa only [Set.insert_subset_iff, Set.singleton_subset_iff] using two_change_support h ha b

end Lax610153Proofs
