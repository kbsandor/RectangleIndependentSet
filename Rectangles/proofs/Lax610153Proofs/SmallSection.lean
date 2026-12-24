import Lax610153.Pieces
import Lax610153Proofs.PanelTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Extensions
open Lax610153.Sectors Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps Lax610153.Pieces

/-- A cross section of the open rectangle has at most one straight piece. -/
theorem cross_small (v : Bool) {l r b t : ℝ} (lr : l < r) (s : ℝ) :
    small (crossCut v l r b t s) := by
  by_cases hs : s ∈ Set.Ioo b t
  · classical
    let e : Segment := ⟨!v, l, r, s, lr⟩
    refine ⟨{e}, by simp, ?_, ?_⟩
    · intro z hz
      refine ⟨e, Finset.mem_singleton_self e, ?_⟩
      cases v
      · exact ⟨hz.2.1, Set.Ioo_subset_Icc_self hz.1⟩
      · exact ⟨Set.Ioo_subset_Icc_self hz.1, hz.2.1⟩
    · intro e' he' p hp
      have same := Finset.mem_singleton.mp he'
      subst e'
      cases v <;> exact ⟨hp, rfl, hs⟩
  · exact ⟨∅, by simp, fun _ hz => (hs hz.2.2).elim, by simp⟩

private theorem relative_interval (o : ℝ) (a : Bool) {b t : ℝ} (bt : b < t) :
    ∃ l r : ℝ, l < r ∧
      (∀ y, rel o a y ∈ Set.Icc b t → y ∈ Set.Icc l r) ∧
      (∀ y ∈ Set.Ioo l r, rel o a y ∈ Set.Ioo b t) := by
  cases a
  · refine ⟨o - t, o - b, by linarith, ?_, ?_⟩
    · intro y hy
      change b ≤ o - y ∧ o - y ≤ t at hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · intro y hy
      change b < o - y ∧ o - y < t
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · refine ⟨o + b, o + t, by linarith, ?_, ?_⟩
    · intro y hy
      change b ≤ y - o ∧ y - o ≤ t at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro y hy
      change b < y - o ∧ y - o < t
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem chart_coord (o : Point) (a : Dir) (z : Point) (v : Bool) :
    coord (chart o a z) v = rel (coord o v) (sign a v) (coord z v) := by
  cases v <;> rfl

private theorem rel_of_offset (o : ℝ) (a : Bool) (x : ℝ) :
    rel o a (offset o x a) = x := by
  cases a <;> simp [rel, offset]

private theorem offset_of_rel (o : ℝ) (a : Bool) (x : ℝ) :
    offset o (rel o a x) a = x := by
  cases a <;> simp [rel, offset]

/-- The inverse chart sends a directed section to a positive closed segment. -/
theorem chart_piece {v : Bool} (o : Point) (a : Dir) (x : ℝ) {b t : ℝ} (bt : b < t) :
    ∃ s : Segment,
      (∀ z, coord (chart o a z) v = x → coord (chart o a z) (!v) ∈ Set.Icc b t →
        z ∈ points s) ∧
      ∀ y ∈ Set.Ioo s.lo s.hi, ∃ u ∈ Set.Ioo b t, chart o a (along s y) = pair v x u := by
  obtain ⟨l, r, lr, closed, inside⟩ := relative_interval (coord o (!v)) (sign a (!v)) bt
  let s : Segment := ⟨v, l, r, offset (coord o v) x (sign a v), lr⟩
  refine ⟨s, ?_, ?_⟩
  · intro z hz hi
    rw [chart_coord] at hz hi
    have level := congrArg (fun u => offset (coord o v) u (sign a v)) hz
    change offset (coord o v) (rel (coord o v) (sign a v) (coord z v)) (sign a v) =
      s.level at level
    rw [offset_of_rel] at level
    have eq : along s (coord z (!v)) = z := by
      cases v
      · exact Prod.ext rfl level.symm
      · exact Prod.ext level.symm rfl
    exact eq ▸ along_mem.mpr (closed _ hi)
  · intro y hy
    refine ⟨rel (coord o (!v)) (sign a (!v)) y, inside y hy, ?_⟩
    cases v <;> simp [chart, along, s, pair, coord, sign, rel_of_offset]

end Lax610153Proofs
