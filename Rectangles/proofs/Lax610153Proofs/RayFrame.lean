import Lax610153.Extensions
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking

theorem ray_continuous (e : Tip) : Continuous (ray e) := by
  have moving : Continuous (position e) := by
    unfold position
    cases hh : e.high
    · simp only [Bool.false_eq_true, if_false]
      exact continuous_const.sub continuous_id
    · simp only [if_true]
      exact continuous_const.add continuous_id
  unfold ray along
  cases hv : e.rod.bar.vertical
  · simp only [Bool.false_eq_true, if_false]
    exact moving.prodMk continuous_const
  · simp only [if_true]
    exact continuous_const.prodMk moving

theorem ray_origin (e : Tip) : ray e 0 ∈ points e.rod.bar := by
  cases hh : e.high <;> cases hv : e.rod.bar.vertical <;>
    simp [ray, position, along, points, trace, hh, hv, e.rod.bar.length_pos.le]

private theorem interval_exit {p a b : ℝ} (h : p ∈ Set.Ioo a b) (high : Bool) :
    ∃ r : ℝ, 0 < r ∧ (if high then p + r else p - r) ∈ Set.Icc a b ∧
      (if high then p + r else p - r) ∉ Set.Ioo a b ∧
      ∀ t ∈ Set.Ico 0 r, (if high then p + t else p - t) ∈ Set.Ioo a b := by
  cases high
  · refine ⟨p - a, sub_pos.mpr h.1, ?_⟩
    simp only [Bool.false_eq_true, if_false]
    have atWall : p - (p - a) = a := by linarith
    rw [atWall]
    refine ⟨⟨le_rfl, h.1.le.trans h.2.le⟩, fun hm => (lt_irrefl a) hm.1, ?_⟩
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [h.2, ht.1]⟩
  · refine ⟨b - p, sub_pos.mpr h.2, ?_⟩
    simp only [if_true]
    have atWall : p + (b - p) = b := by linarith
    rw [atWall]
    refine ⟨⟨h.1.le.trans h.2.le, le_rfl⟩, fun hm => (lt_irrefl b) hm.2, ?_⟩
    intro t ht
    exact ⟨by linarith [h.1, ht.1], by linarith [ht.2]⟩

theorem ray_frame {B : Box ℝ} {e : Tip} (hi : points e.rod.bar ⊆ openBox B) :
    ∃ r : ℝ, 0 < r ∧ ray e r ∈ rim B ∧
      ∀ t ∈ Set.Ico 0 r, ray e t ∈ openBox B := by
  have start := hi (ray_origin e)
  have fixed {a b : ℝ} {p : ℝ} (h : p ∈ Set.Ioo a b) : p ∈ Set.Icc a b :=
    ⟨h.1.le, h.2.le⟩
  have move (t : ℝ) :
      position e t = if e.high then position e 0 + t else position e 0 - t := by
    cases hh : e.high <;> simp [position, hh]
  cases hv : e.rod.bar.vertical
  · simp only [ray, along, hv, Bool.false_eq_true, if_false, openBox, Set.mem_prod] at start
    obtain ⟨hm, hs⟩ := start
    obtain ⟨r, hr, hc, hn, hb⟩ := interval_exit hm e.high
    refine ⟨r, hr, ?_, ?_⟩
    · simp only [ray, along, hv, Bool.false_eq_true, if_false, rim,
        boxSet, openBox, Set.mem_sdiff, Set.mem_prod]
      rw [move r]
      exact ⟨⟨hc, fixed hs⟩, fun ho => hn ho.1⟩
    · intro t ht
      simp only [ray, along, hv, Bool.false_eq_true, if_false, openBox, Set.mem_prod]
      rw [move t]
      exact ⟨hb t ht, hs⟩
  · simp only [ray, along, hv, if_true, openBox, Set.mem_prod] at start
    obtain ⟨hs, hm⟩ := start
    obtain ⟨r, hr, hc, hn, hb⟩ := interval_exit hm e.high
    refine ⟨r, hr, ?_, ?_⟩
    · simp only [ray, along, hv, if_true, rim, boxSet, openBox, Set.mem_sdiff, Set.mem_prod]
      rw [move r]
      exact ⟨⟨fixed hs, hc⟩, fun ho => hn ho.2⟩
    · intro t ht
      simp only [ray, along, hv, if_true, openBox, Set.mem_prod]
      rw [move t]
      exact ⟨hs, hb t ht⟩

end Lax610153Proofs
