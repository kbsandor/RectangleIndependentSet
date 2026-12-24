import Lax610153.Regions
import Lax610153.Spines
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open scoped Topology

private def segmentBounds (s : Segment) : Box ℝ :=
  if s.vertical then ⟨⟨s.level, s.level⟩, ⟨s.lo, s.hi⟩⟩
  else ⟨⟨s.lo, s.hi⟩, ⟨s.level, s.level⟩⟩

private theorem points_eq_bounds (s : Segment) : points s = boxSet (segmentBounds s) := by
  cases v : s.vertical <;> simp [points, segmentBounds, v, boxSet, trace, Set.Icc_self]

private theorem segment_bounds_order (s : Segment) :
    (segmentBounds s).x.lo ≤ (segmentBounds s).x.hi ∧
      (segmentBounds s).y.lo ≤ (segmentBounds s).y.hi := by
  cases v : s.vertical <;> simp [segmentBounds, v, s.length_pos.le]

private theorem compact_segment (s : Segment) : IsCompact (points s) := by
  rw [points_eq_bounds, boxSet]
  exact isCompact_Icc.prod isCompact_Icc

private def expandBox (Q : Box ℝ) (e : ℝ) : Box ℝ :=
  ⟨⟨Q.x.lo - e, Q.x.hi + e⟩, ⟨Q.y.lo - e, Q.y.hi + e⟩⟩

private theorem near_interval {a b z e : ℝ} (ab : a ≤ b) (pos : 0 ≤ e)
    (hz : z ∈ Set.Icc (a - e) (b + e)) : ∃ x ∈ Set.Icc a b, dist z x ≤ e := by
  by_cases early : z < a
  · refine ⟨a, ⟨le_rfl, ab⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr early.le)]
    linarith [hz.1]
  · by_cases late : b < z
    · refine ⟨b, ⟨ab, le_rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr late.le)]
      linarith [hz.2]
    · exact ⟨z, ⟨le_of_not_gt early, le_of_not_gt late⟩, by simpa using pos⟩

private theorem expanded_box {Q : Box ℝ} {δ : ℝ} (pos : 0 < δ)
    (x : Q.x.lo ≤ Q.x.hi) (y : Q.y.lo ≤ Q.y.hi) :
    let U := expandBox Q (δ / 2)
    proper U ∧ boxSet Q ⊆ interior (boxSet U) ∧
      boxSet U ⊆ Metric.thickening δ (boxSet Q) := by
  have halfPos := half_pos pos
  refine ⟨⟨by change Q.x.lo - δ / 2 < Q.x.hi + δ / 2; linarith,
      by change Q.y.lo - δ / 2 < Q.y.hi + δ / 2; linarith⟩, ?_, ?_⟩
  · rw [boxSet, boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    intro z hz
    change (Q.x.lo - δ / 2 < z.1 ∧ z.1 < Q.x.hi + δ / 2) ∧
      (Q.y.lo - δ / 2 < z.2 ∧ z.2 < Q.y.hi + δ / 2)
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  · intro z hz
    obtain ⟨a, ha, da⟩ := near_interval x halfPos.le hz.1
    obtain ⟨b, hb, db⟩ := near_interval y halfPos.le hz.2
    apply Metric.ball_subset_thickening (show (a,b) ∈ boxSet Q from ⟨ha,hb⟩) δ
    exact show dist z (a,b) < δ by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨da.trans_lt (half_lt_self pos), db.trans_lt (half_lt_self pos)⟩

/-- A finite disjoint segment family has pairwise disjoint closed rectangular
neighborhoods, each inside any prescribed open neighborhood of its segment. -/
theorem segment_boxes_of_disjoint {ι : Type} {S : ι → Segment} {V : Finset ι}
    (apart : (V : Set ι).PairwiseDisjoint fun i => points (S i)) (O : ι → Region) (openO : ∀ i ∈ V, IsOpen (O i))
    (inside : ∀ i ∈ V, points (S i) ⊆ O i) :
    ∃ H : ι → Box ℝ,
      (∀ i ∈ V, proper (H i) ∧ points (S i) ⊆ interior (boxSet (H i)) ∧ boxSet (H i) ⊆ O i) ∧
      (V : Set ι).PairwiseDisjoint (fun i => boxSet (H i)) := by
  have contained : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V,
      Metric.thickening δ (points (S i)) ⊆ O i := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    obtain ⟨e, he, room⟩ := (compact_segment (S i)).exists_thickening_subset_open
      (openO i hi) (inside i hi)
    filter_upwards [Ioo_mem_nhdsGT he] with δ hδ
    exact (Metric.thickening_mono hδ.2.le _).trans room
  have separate : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      Disjoint (Metric.thickening δ (points (S i))) (Metric.thickening δ (points (S j))) := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    apply (Filter.eventually_all_finset V).2
    intro j hj
    by_cases different : i ≠ j
    · obtain ⟨e, he, apart⟩ := (apart hi hj different).exists_thickenings
        (compact_segment (S i)) (compact_segment (S j)).isClosed
      filter_upwards [Ioo_mem_nhdsGT he] with δ hδ _
      exact apart.mono (Metric.thickening_mono hδ.2.le _) (Metric.thickening_mono hδ.2.le _)
    · exact Filter.Eventually.of_forall (fun _ h => (different h).elim)
  have positive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ hδ using hδ.1
  obtain ⟨δ, pos, room, apart⟩ := (positive.and (contained.and separate)).exists
  let H (i : ι) := expandBox (segmentBounds (S i)) (δ / 2)
  have each (i : ι) : proper (H i) ∧ points (S i) ⊆ interior (boxSet (H i)) ∧
      boxSet (H i) ⊆ Metric.thickening δ (points (S i)) := by
    rw [points_eq_bounds]
    exact expanded_box pos (segment_bounds_order (S i)).1 (segment_bounds_order (S i)).2
  refine ⟨H, fun i hi => ⟨(each i).1, (each i).2.1, (each i).2.2.trans (room i hi)⟩, ?_⟩
  intro i hi j hj diff
  exact (apart i hi j hj diff).mono (each i).2.2 (each j).2.2

theorem segment_boxes {ι : Type} {S : ι → Segment} {V : Finset ι} {B : Box ℝ}
    (input : Free S V B) (O : ι → Region) (openO : ∀ i ∈ V, IsOpen (O i))
    (inside : ∀ i ∈ V, points (S i) ⊆ O i) :
    ∃ H : ι → Box ℝ,
      (∀ i ∈ V, proper (H i) ∧ points (S i) ⊆ interior (boxSet (H i)) ∧ boxSet (H i) ⊆ O i) ∧
      (V : Set ι).PairwiseDisjoint (fun i => boxSet (H i)) :=
  segment_boxes_of_disjoint input.separate O openO inside

end Lax610153Proofs
