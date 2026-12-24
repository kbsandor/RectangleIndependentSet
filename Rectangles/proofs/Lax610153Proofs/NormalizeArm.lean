import Lax610153.Sweeps
import Lax610153Proofs.PanelTheorem
import Lax610153Proofs.ChartMotion

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Sectors Lax610153.Patterns Lax610153.Arms Lax610153.Shapes Lax610153.Sweeps

private theorem chart_along_rod (o : Point) (a : Dir) (s : Segment) (t : ℝ) :
    chart o a (along s t) =
      pair s.vertical (rel (coord o s.vertical) (sign a s.vertical) s.level)
        (rel (coord o (!s.vertical)) (sign a (!s.vertical)) t) := by
  cases hv : s.vertical <;> simp [chart, along, pair, coord, sign, hv]

private theorem relative_path {x y : ℝ} {a b : Bool}
    (tip : y ∈ PathTo x y b) (pos : 0 < rel x a y) :
    rel x a '' PathTo x y b = Set.Ioc 0 (rel x a y) := by
  have eq : a = b := by
    cases a <;> cases b
    · rfl
    · change 0 < x - y at pos
      exact (not_lt_of_ge (sub_pos.mp pos).le tip.1).elim
    · change 0 < y - x at pos
      exact (not_lt_of_ge (sub_pos.mp pos).le tip.2).elim
    · rfl
  subst a
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    cases b <;> simp only [PathTo, rel, Bool.false_eq_true, if_false, if_true,
      Set.mem_Ico, Set.mem_Ioc] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
  · intro hz
    refine ⟨offset x z b, ?_, ?_⟩
    · cases b <;> simp only [PathTo, rel, offset, Bool.false_eq_true, if_false, if_true,
        Set.mem_Ico, Set.mem_Ioc] at hz ⊢ <;> constructor <;> linarith [hz.1, hz.2]
    · cases b <;> simp [rel, offset]

private theorem pair_band_bounds {l r : Point} {v : Bool} {b h : ℝ}
    (inside : pair v b h ∈ interior (band l r)) : 0 < h ∧ h < coord r (!v) := by
  obtain ⟨hx, hy, upperX, upperY⟩ := band_inside inside
  cases v
  · exact ⟨hx, upperX⟩
  · exact ⟨hy, upperY⟩

/-- A supported arm, measured from its base on the other axis, is a positive stick. -/
theorem normalized_arm {w : Stroke} {x : ℝ} {l r o : Point} {a : Dir}
    (base : x = coord o (!sideOf w))
    (within : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (held : chart o a '' arm w.tip x ⊆ interior (band l r)) :
    let v := sideOf w
    let b := rel (coord o v) (sign a v) w.tip.rod.bar.level
    let h := rel (coord o (!v)) (sign a (!v)) (tipCoord w.tip)
    0 < h ∧ h < coord r (!v) ∧ chart o a '' arm w.tip x = stick v b h := by
  let v := sideOf w
  let b := rel (coord o v) (sign a v) w.tip.rod.bar.level
  let h := rel (coord o (!v)) (sign a (!v)) (tipCoord w.tip)
  change 0 < h ∧ h < coord r (!v) ∧ chart o a '' arm w.tip x = stick v b h
  have tip : ray w.tip 0 = along w.tip.rod.bar (tipCoord w.tip) := by
    simp [ray, position, tipCoord]
  have inside := held (Set.mem_image_of_mem (chart o a) (tip_in_arm w.tip within))
  rw [tip, chart_along_rod] at inside
  have bounds : 0 < h ∧ h < coord r (!v) := pair_band_bounds inside
  refine ⟨bounds.1, bounds.2, ?_⟩
  have parameter : tipCoord w.tip ∈ PathTo x (tipCoord w.tip) w.tip.high := by
    cases hh : w.tip.high <;> simp [PathTo, tipCoord, hh, within.1, within.2]
  have htip : rel x (sign a (!v)) (tipCoord w.tip) = h := by
    rw [base]
  have chart_eq (t : ℝ) :
      chart o a (along w.tip.rod.bar t) = pair v b (rel x (sign a (!v)) t) := by
    rw [chart_along_rod, base]
    rfl
  calc
    chart o a '' arm w.tip x =
        pair v b '' (rel x (sign a (!v)) '' PathTo x (tipCoord w.tip) w.tip.high) := by
      simp only [arm, Set.image_image]
      exact Set.image_congr' chart_eq
    _ = stick v b h := by
      have path := relative_path parameter (htip.symm ▸ bounds.1)
      rw [path, htip, stick]

end Lax610153Proofs
