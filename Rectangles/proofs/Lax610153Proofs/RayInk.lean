import Lax610153.Extensions
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs

open Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking

private theorem points_image_along (s : Segment) :
    points s = along s '' Set.Icc s.lo s.hi := by
  ext p
  constructor
  · rcases p with ⟨x, y⟩
    intro hp
    cases h : s.vertical
    · have hxy : x ∈ Set.Icc s.lo s.hi ∧ y = s.level := by
        simpa [points, trace, h] using hp
      exact ⟨x, hxy.1, by simp [along, h, hxy.2]⟩
    · have hxy : x = s.level ∧ y ∈ Set.Icc s.lo s.hi := by
        simpa [points, h] using hp
      exact ⟨y, hxy.2, by simp [along, h, hxy.1]⟩
  · rintro ⟨x, hx, rfl⟩
    cases h : s.vertical <;> simp [points, trace, along, h, hx]

private noncomputable def inkLo (w : Stroke) : ℝ :=
  if w.tip.high then w.tip.rod.bar.hi else w.tip.rod.bar.lo - w.len

private noncomputable def inkHi (w : Stroke) : ℝ :=
  if w.tip.high then w.tip.rod.bar.hi + w.len else w.tip.rod.bar.lo

private theorem position_image (w : Stroke) :
    position w.tip '' Set.Icc 0 w.len = Set.Icc (inkLo w) (inkHi w) := by
  ext x
  cases h : w.tip.high <;> simp only [Set.mem_image, Set.mem_Icc, position, h,
    Bool.false_eq_true, if_false, if_true, inkLo, inkHi]
  · constructor
    · rintro ⟨t, ⟨ht0, htl⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hr⟩
      exact ⟨w.tip.rod.bar.lo - x, ⟨by linarith, by linarith⟩, by linarith⟩
  · constructor
    · rintro ⟨t, ⟨ht0, htl⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hr⟩
      exact ⟨x - w.tip.rod.bar.hi, ⟨by linarith, by linarith⟩, by linarith⟩

private theorem ink_image_along (w : Stroke) :
    ink w = along w.tip.rod.bar '' Set.Icc (inkLo w) (inkHi w) := by
  rw [← position_image, Set.image_image]
  rfl

theorem ink_segment (w : Stroke) :
    ∃ s : Segment, ink w = points s ∧ s.vertical = w.tip.rod.bar.vertical ∧
      s.level = w.tip.rod.bar.level := by
  have hspan : inkLo w < inkHi w := by
    cases h : w.tip.high <;> simp [inkLo, inkHi, h] <;> linarith [w.pos]
  let s : Segment := ⟨w.tip.rod.bar.vertical, inkLo w, inkHi w, w.tip.rod.bar.level, hspan⟩
  refine ⟨s, ?_, rfl, rfl⟩
  rw [ink_image_along, points_image_along]
  rfl

theorem ink_joins (w : Stroke) :
    ∃ l r : ℝ, l < position w.tip 0 ∧ position w.tip 0 < r ∧
      ∀ x ∈ Set.Ioo l r, along w.tip.rod.bar x ∈ points w.tip.rod.bar ∪ ink w := by
  rw [ink_image_along, points_image_along]
  cases h : w.tip.high
  · refine ⟨inkLo w, w.tip.rod.bar.hi, ?_, ?_, ?_⟩
    · simp [inkLo, position, h, w.pos]
    · simpa [position, h] using w.tip.rod.bar.length_pos
    · intro x hx
      by_cases hxl : x ≤ w.tip.rod.bar.lo
      · exact Or.inr ⟨x, ⟨hx.1.le, by simpa [inkHi, h] using hxl⟩, rfl⟩
      · exact Or.inl ⟨x, ⟨(lt_of_not_ge hxl).le, hx.2.le⟩, rfl⟩
  · refine ⟨w.tip.rod.bar.lo, inkHi w, ?_, ?_, ?_⟩
    · simpa [position, h] using w.tip.rod.bar.length_pos
    · simp [inkHi, position, h, w.pos]
    · intro x hx
      by_cases hxr : x ≤ w.tip.rod.bar.hi
      · exact Or.inl ⟨x, ⟨hx.1.le, hxr⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨by simpa [inkLo, h] using (lt_of_not_ge hxr).le, hx.2.le⟩, rfl⟩

theorem ink_interior (w : Stroke) {t : ℝ} (ht : t ∈ Set.Ioo 0 w.len) :
    ∃ l r : ℝ, l < position w.tip t ∧ position w.tip t < r ∧
      ∀ x ∈ Set.Ioo l r, along w.tip.rod.bar x ∈ ink w := by
  refine ⟨inkLo w, inkHi w, ?_, ?_, ?_⟩
  · cases h : w.tip.high <;> simp [inkLo, position, h] <;> linarith [ht.1, ht.2]
  · cases h : w.tip.high <;> simp [inkHi, position, h] <;> linarith [ht.1, ht.2]
  · rw [ink_image_along]
    exact fun x hx => ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩

end Lax610153Proofs
