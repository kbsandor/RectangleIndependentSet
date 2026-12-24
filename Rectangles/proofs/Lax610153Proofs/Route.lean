import Lax610153.Arms
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns Lax610153.Atlas
open Lax610153.Panels Lax610153.Orders Lax610153.Banks Lax610153.Arms

variable {B : Cell} {D : Set Rod} {E : Set Stroke} {w : Stroke} {x t : ℝ}

theorem route_end (w : Stroke) (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi) :
    position w.tip w.len ∈ route w x := by
  cases hh : w.tip.high
  · simp only [route, PathTo, hh, Bool.false_eq_true, if_false, Set.mem_Ico, le_refl,
      true_and, position]
    linarith [hx.1, w.pos]
  · simp only [route, PathTo, hh, if_true, Set.mem_Ioc, le_refl, and_true, position]
    linarith [hx.2, w.pos]

theorem route_connected (w : Stroke) (x : ℝ) : IsPreconnected (route w x) := by
  cases hh : w.tip.high
  · simpa [route, PathTo, hh] using
      (isPreconnected_Ico : IsPreconnected (Set.Ico (position w.tip w.len) x))
  · simpa [route, PathTo, hh] using
      (isPreconnected_Ioc : IsPreconnected (Set.Ioc x (position w.tip w.len)))

private theorem route_parts (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (ht : t ∈ route w x) :
    t ∈ Set.Icc w.tip.rod.bar.lo w.tip.rod.bar.hi ∨
      ∃ u ∈ Set.Icc 0 w.len, position w.tip u = t := by
  cases hh : w.tip.high
  · have bounds : w.tip.rod.bar.lo - w.len ≤ t ∧ t < x := by
      simpa [route, PathTo, position, hh] using ht
    by_cases h : w.tip.rod.bar.lo ≤ t
    · exact Or.inl ⟨h, bounds.2.le.trans hx.2.le⟩
    · refine Or.inr ⟨w.tip.rod.bar.lo - t, ⟨sub_nonneg.mpr (le_of_not_ge h), ?_⟩, ?_⟩
      · linarith [bounds.1]
      · simp [position, hh]
  · have bounds : x < t ∧ t ≤ w.tip.rod.bar.hi + w.len := by
      simpa [route, PathTo, position, hh] using ht
    by_cases h : t ≤ w.tip.rod.bar.hi
    · exact Or.inl ⟨hx.1.le.trans bounds.1.le, h⟩
    · refine Or.inr ⟨t - w.tip.rod.bar.hi, ⟨sub_nonneg.mpr (le_of_not_ge h), ?_⟩, ?_⟩
      · linarith [bounds.2]
      · simp [position, hh, add_sub_cancel]

private theorem along_branch {s : Segment} {W : Region} {l r : ℝ}
    (lt : l < t) (tr : t < r) (cover : ∀ y ∈ Set.Ioo l r, along s y ∈ W) (a : Bool) :
    Branch W (along s t) s.vertical a := by
  cases a
  · refine ⟨(t - l) / 2, half_pos (sub_pos.mpr lt), fun u hu => ?_⟩
    have hu' := cover (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    cases hv : s.vertical <;> simpa [shift, along, offset, hv] using hu'
  · refine ⟨(r - t) / 2, half_pos (sub_pos.mpr tr), fun u hu => ?_⟩
    have hu' := cover (t + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    cases hv : s.vertical <;> simpa [shift, along, offset, hv] using hu'

/-- Before the stopping point the route stays in the frame and runs
through a straight wall interval. The original tip can lie in this interval. -/
theorem route_body (h : Diagram B D) (hist : Drawn B D E) (hw : w ∈ E)
    (hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi) (ht : t ∈ route w x)
    (ne : t ≠ position w.tip w.len) :
    along w.tip.rod.bar t ∈ openBox B ∧
      (∀ a, Branch (walls B D E) (along w.tip.rod.bar t) w.tip.rod.bar.vertical a) := by
  obtain ⟨_, _, _, he, _, first⟩ := drawn_first hist hw
  constructor
  · rcases route_parts hx ht with rod | ⟨u, hu, eq⟩
    · exact h.inside _ he (along_mem.mpr rod)
    · rw [← eq]
      exact (first_within_frame h he first).2 u
        ⟨hu.1, lt_of_le_of_ne hu.2 (fun ue => ne (eq.symm.trans (congrArg _ ue)))⟩
  · have cover (y : ℝ) (hy : y ∈ route w x) : along w.tip.rod.bar y ∈ walls B D E := by
      rcases route_parts hx hy with rod | ⟨u, hu, eq⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨w.tip.rod, he, along_mem.mpr rod⟩))
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, hw, u, hu, congrArg _ eq⟩)
    cases hh : w.tip.high
    · have ht' : position w.tip w.len ≤ t ∧ t < x := by simpa [route, PathTo, hh] using ht
      exact along_branch (lt_of_le_of_ne ht'.1 ne.symm) ht'.2
        (fun y hy => cover y (by simpa [route, PathTo, hh] using And.intro hy.1.le hy.2))
    · have ht' : x < t ∧ t ≤ position w.tip w.len := by simpa [route, PathTo, hh] using ht
      exact along_branch ht'.1 (lt_of_le_of_ne ht'.2 ne)
        (fun y hy => cover y (by simpa [route, PathTo, hh] using And.intro hy.1 hy.2.le))

theorem arm_route (w : Stroke) (_hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (ht : t ∈ PathTo x (tipCoord w.tip) w.tip.high) :
    t ∈ route w x ∧ t ≠ position w.tip w.len := by
  cases hh : w.tip.high
  · have bounds : w.tip.rod.bar.lo ≤ t ∧ t < x := by simpa [PathTo, tipCoord, hh] using ht
    have lt : w.tip.rod.bar.lo - w.len < t := by linarith [bounds.1, w.pos]
    simpa [route, PathTo, position, hh] using
      (show (w.tip.rod.bar.lo - w.len ≤ t ∧ t < x) ∧
          t ≠ w.tip.rod.bar.lo - w.len from ⟨⟨lt.le, bounds.2⟩, lt.ne'⟩)
  · have bounds : x < t ∧ t ≤ w.tip.rod.bar.hi := by simpa [PathTo, tipCoord, hh] using ht
    have lt : t < w.tip.rod.bar.hi + w.len := by linarith [bounds.2, w.pos]
    simpa [route, PathTo, position, hh] using
      (show (x < t ∧ t ≤ w.tip.rod.bar.hi + w.len) ∧
          t ≠ w.tip.rod.bar.hi + w.len from ⟨⟨bounds.1, lt.le⟩, lt.ne⟩)

end Lax610153Proofs
