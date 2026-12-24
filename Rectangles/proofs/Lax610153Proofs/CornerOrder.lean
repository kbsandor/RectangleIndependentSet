import Lax610153.Patterns
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns

variable {R : Cell} {D M : Set Rod} {L : Labels} {d e : Dir} {v : Bool}

theorem opposite_coord (r : proper R) (ne : sign d v ≠ sign e v) :
    farther (coord (corner R d) v) (coord (corner R e) v) (sign d v) := by
  cases v
  · have length := r.2
    cases hd : d.2 <;> cases he : e.2 <;> simp_all [sign, farther, coord, corner, edge]
  · have length := r.1
    cases hd : d.1 <;> cases he : e.1 <;> simp_all [sign, farther, coord, corner, edge]

theorem equal_coord (R : Cell) (eq : sign d v = sign e v) :
    coord (corner R d) v = coord (corner R e) v := by
  cases v
  · have h : d.2 = e.2 := eq
    simp [coord, corner, h]
  · have h : d.1 = e.1 := eq
    simp [coord, corner, h]

theorem away_increases {x y c : ℝ} {a : Bool} (dir : away x c a) (le : farther x y a) :
    |x - c| < |y - c| := by
  cases a
  · change x ≤ c at dir
    change y < x at le
    rw [abs_of_nonpos (sub_nonpos.mpr dir),
      abs_of_nonpos (sub_nonpos.mpr (le.le.trans dir))]
    linarith
  · change c ≤ x at dir
    change x < y at le
    rw [abs_of_nonneg (sub_nonneg.mpr dir),
      abs_of_nonneg (sub_nonneg.mpr (dir.trans le.le))]
    linarith

theorem stop_sign (w : Stroke) (a : Bool) :
    sign (atStop w a) w.tip.rod.bar.vertical = a := by
  cases h : w.tip.rod.bar.vertical <;> simp [atStop, sign, h]

theorem axes_unique (m : SpinesOf D M) {u x y : ℝ}
    (sp : spineAt M (nameAt L d v) (!v) u)
    (p : axisOf M (pairAt L d) v x) (q : axisOf M (pairAt L d) v y) :
    x = y := by
  obtain ⟨k, hk, kl, kv, _⟩ := sp
  have different {i : Rod} (hi : i ∈ M) (iv : i.bar.vertical = v) :
      some i.label ≠ nameAt L d v := by
    intro eq
    have ik := m.labels hi hk (Option.some.inj (eq.trans kl.symm))
    have clash := iv.symm.trans ((congrArg (fun j : Rod => j.bar.vertical) ik).trans kv)
    cases v <;> contradiction
  have remaining {a : Option ℕ} (ha : a ∈ pairAt L d) (ne : a ≠ nameAt L d v) :
      a = nameAt L d (!v) := by
    cases v
    · simp [pairAt, nameAt] at ha ne ⊢
      exact ha.resolve_left ne
    · simp [pairAt, nameAt] at ha ne ⊢
      exact ha.resolve_right ne
  obtain ⟨a, ha, i, hi, il, iv, ix⟩ := p
  obtain ⟨b, hb, j, hj, jl, jv, jy⟩ := q
  have same := (remaining ha (fun eq => different hi iv (il.trans eq))).trans
    (remaining hb (fun eq => different hj jv (jl.trans eq))).symm
  have eq := m.labels hi hj (Option.some.inj (il.trans (same.trans jl.symm)))
  exact ix.symm.trans ((congrArg (fun k : Rod => k.bar.level) eq).trans jy)

end Lax610153Proofs
