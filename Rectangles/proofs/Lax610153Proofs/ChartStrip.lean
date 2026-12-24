import Lax610153.Shapes
import Lax610153Proofs.PanelTheorem

/-!
# The signed chart of a tile between two contacts
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Groups
open Lax610153.Sectors Lax610153.Patterns Lax610153.Arms Lax610153.Shapes

private theorem rel_bounds (I : Interval ℝ) (o : ℝ) (a : Bool) (u : ℝ) :
    u ∈ Set.Icc I.lo I.hi ↔
      rel o a u ∈ Set.Icc (rel o a (edge I a)) (rel o a (edge I (!a))) := by
  cases a <;> simp only [rel, edge, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true, Set.mem_Icc] <;> constructor <;> rintro ⟨l, r⟩ <;>
    exact ⟨by linarith, by linarith⟩

private theorem rel_ordered {I : Interval ℝ} (h : I.lo < I.hi) (o : ℝ) (a : Bool) :
    rel o a (edge I a) < rel o a (edge I (!a)) := by
  cases a <;> simp only [rel, edge, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] <;> linarith

private theorem facing_axis {I : Interval ℝ} {o : ℝ} {a d : Bool} (h : I.lo < I.hi)
    (nonneg : 0 ≤ rel o a (edge I a)) (atAxis : edge I (!d) = o) :
    d = !a := by
  cases a <;> cases d <;> simp_all [rel, edge] <;> linarith

private theorem opposite_sign {a b : Bool} (hne : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem opposite_ne (a : Bool) : (!a) ≠ a := by
  cases a <;> decide

private theorem chart_at_origin (o : ℝ) (a : Bool) : rel o a o = 0 := by
  cases a <;> simp [rel]

private theorem box_with_corner {R : Cell} (sz : proper R) (d : Dir) :
    corner R d ∈ boxSet R := by
  have closed {I : Interval ℝ} (h : I.lo ≤ I.hi) (a : Bool) :
      edge I a ∈ Set.Icc I.lo I.hi := by
    cases a <;> simp [edge, h]
  exact ⟨closed sz.1.le d.1, closed sz.2.le d.2⟩

theorem chart_strip {R : Cell} {o : Point} {a d e : Dir} {v : Bool} (sz : proper R)
    (quadrant : ∀ z ∈ boxSet R, 0 ≤ (chart o a z).1 ∧ 0 ≤ (chart o a z).2)
    (same : sign d v = sign e v) (diff : sign d (!v) ≠ sign e (!v))
    (axis : edge (normalAxis R v) (!(sign d v)) = coord o v)
    (go : sign d (!v) = sign a (!v)) :
    insideDir a d ∧ ¬ insideDir a e ∧
      strip o a R (chart o a (corner R d)) (chart o a (corner R e)) := by
  let lx := rel o.1 a.1 (edge R.x a.1)
  let hx := rel o.1 a.1 (edge R.x (!a.1))
  let ly := rel o.2 a.2 (edge R.y a.2)
  let hy := rel o.2 a.2 (edge R.y (!a.2))
  have orderedX : lx < hx := rel_ordered sz.1 o.1 a.1
  have orderedY : ly < hy := rel_ordered sz.2 o.2 a.2
  have ⟨nonnegX, nonnegY⟩ : 0 ≤ lx ∧ 0 ≤ ly := quadrant (corner R a) (box_with_corner sz a)
  have inChart (z : Point) : z ∈ boxSet R ↔
      (chart o a z).1 ∈ Set.Icc lx hx ∧ (chart o a z).2 ∈ Set.Icc ly hy :=
    (rel_bounds R.x o.1 a.1 z.1).and (rel_bounds R.y o.2 a.2 z.2)
  cases v
  · change d.1 = a.1 at go
    change d.1 ≠ e.1 at diff
    change d.2 = e.2 at same
    change edge R.y (!d.2) = o.2 at axis
    have dy := facing_axis sz.2 nonnegY axis
    have ex : e.1 = !a.1 := (opposite_sign diff).trans (congrArg Bool.not go)
    have ey := same.symm.trans dy
    have zy : ly = 0 := by
      rw [dy, Bool.not_not] at axis
      exact (congrArg (rel o.2 a.2) axis).trans (chart_at_origin _ _)
    have p : chart o a (corner R d) = (lx, hy) := by simp [chart, corner, lx, hy, go, dy]
    have q : chart o a (corner R e) = (hx, hy) := by simp [chart, corner, hx, hy, ex, ey]
    have yPos : 0 < hy := zy ▸ orderedY
    refine ⟨Or.inl ⟨go, dy.symm ▸ opposite_ne a.2⟩, ?_, ?_⟩
    · rw [insideDir, ex, ey]
      cases a.1 <;> cases a.2 <;> decide
    rw [p, q]
    refine ⟨⟨nonnegX, yPos.le⟩, ?_, Or.inr rfl, nonnegX.trans_lt orderedX, yPos, ?_⟩
    · exact lt_of_le_not_ge ⟨orderedX.le, le_rfl⟩ (fun h => orderedX.not_ge h.1)
    intro z
    rw [inChart z, zy]
    constructor
    · rintro ⟨⟨xl, xu⟩, yl, yu⟩
      exact ⟨nonnegX.trans xl, yl, xu, yu, Or.inl ⟨orderedX, xl⟩⟩
    · rintro ⟨_, yl, xu, yu, xl | impossible⟩
      · exact ⟨⟨xl.2, xu⟩, yl, yu⟩
      · exact (lt_irrefl _ impossible.1).elim
  · change d.2 = a.2 at go
    change d.2 ≠ e.2 at diff
    change d.1 = e.1 at same
    change edge R.x (!d.1) = o.1 at axis
    have dx := facing_axis sz.1 nonnegX axis
    have ey : e.2 = !a.2 := (opposite_sign diff).trans (congrArg Bool.not go)
    have ex := same.symm.trans dx
    have zx : lx = 0 := by
      rw [dx, Bool.not_not] at axis
      exact (congrArg (rel o.1 a.1) axis).trans (chart_at_origin _ _)
    have p : chart o a (corner R d) = (hx, ly) := by simp [chart, corner, hx, ly, go, dx]
    have q : chart o a (corner R e) = (hx, hy) := by simp [chart, corner, hx, hy, ex, ey]
    have xPos : 0 < hx := zx ▸ orderedX
    refine ⟨Or.inr ⟨dx.symm ▸ opposite_ne a.1, go⟩, ?_, ?_⟩
    · rw [insideDir, ex, ey]
      cases a.1 <;> cases a.2 <;> decide
    rw [p, q]
    refine ⟨⟨xPos.le, nonnegY⟩, ?_, Or.inl rfl, xPos, nonnegY.trans_lt orderedY, ?_⟩
    · exact lt_of_le_not_ge ⟨le_rfl, orderedY.le⟩ (fun h => orderedY.not_ge h.2)
    intro z
    rw [inChart z, zx]
    constructor
    · rintro ⟨⟨xl, xu⟩, yl, yu⟩
      exact ⟨xl, nonnegY.trans yl, xu, yu, Or.inr ⟨orderedY, yl⟩⟩
    · rintro ⟨xl, _, xu, yu, impossible | yl⟩
      · exact (lt_irrefl _ impossible.1).elim
      · exact ⟨⟨xl, xu⟩, yl.2, yu⟩

end Lax610153Proofs
