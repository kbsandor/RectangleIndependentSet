import Lax610153Proofs.CopyRestore
import Mathlib.Topology.Order.LeftRightNhds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open scoped Topology

private noncomputable def markerInterval (a δ : ℝ) : Interval ℝ :=
  ⟨a - δ / 2, a + δ / 2⟩

private theorem separated_intervals {a b δ : ℝ} (h : δ < b - a) :
    Disjoint (Set.Icc (a - δ / 2) (a + δ / 2)) (Set.Icc (b - δ / 2) (b + δ / 2)) := by
  exact Set.disjoint_left.mpr (fun _ ha hb => by linarith [ha.2, hb.1])

private theorem marker_intervals_apart {ι : Type} (V : Finset ι) (f : ι → ℝ)
    (injective : Set.InjOn f (V : Set ι)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (V : Set ι).PairwiseDisjoint
      (fun i => Set.Icc (f i - δ / 2) (f i + δ / 2)) := by
  have each : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
      Disjoint (Set.Icc (f i - δ / 2) (f i + δ / 2))
        (Set.Icc (f j - δ / 2) (f j + δ / 2)) := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    apply (Filter.eventually_all_finset V).2
    intro j hj
    by_cases diff : i ≠ j
    · rcases lt_or_gt_of_ne (fun eq => diff (injective hi hj eq)) with order | order
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr order)] with δ near _
        exact separated_intervals near.2
      · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr order)] with δ near _
        exact (separated_intervals near.2).symm
    · exact Filter.Eventually.of_forall fun _ ne => (diff ne).elim
  exact each.mono (fun _ h _ hi _ hj ne => h _ hi _ hj ne)

private theorem marker_box_near {a b δ : ℝ} (pos : 0 < δ) :
    boxSet (⟨markerInterval a δ, markerInterval b δ⟩ : Box ℝ) ⊆
      Metric.ball (a,b) δ := by
  intro z hz
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  change (a - δ / 2 ≤ z.1 ∧ z.1 ≤ a + δ / 2) ∧
    (b - δ / 2 ≤ z.2 ∧ z.2 ≤ b + δ / 2) at hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

/-- Place one marker box around an endpoint of each segment. Disjoint
coordinate projections ensure that a coordinate line meets at most one box. -/
theorem marker_boxes {ι : Type} {S : ι → Segment} {V : Finset ι} {B : Box ℝ}
    (input : Free S V B) {P : Region} (inside : ∀ i ∈ V, points (S i) ⊆ interior P) :
    ∃ H : ι → Box ℝ,
      (∀ i ∈ V, proper (H i) ∧ boxSet (H i) ⊆ interior P ∧
        (points (S i) ∩ boxSet (H i)).Nonempty) ∧
      (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).x.lo (H i).x.hi) ∧
      (V : Set ι).PairwiseDisjoint (fun i => Set.Icc (H i).y.lo (H i).y.hi) := by
  let x (i : ι) := copyEndpoint false false (S i)
  let y (i : ι) := copyEndpoint true false (S i)
  let p (i : ι) : Point := (x i, y i)
  have endpoint (i : ι) : p i ∈ points (S i) := by
    cases hv : (S i).vertical <;>
      simp [p, x, y, points, trace, copyEndpoint, hv, (S i).length_pos.le]
  have distinct (axis : Bool) : Set.InjOn (fun i => copyEndpoint axis false (S i)) (V : Set ι) := by
    intro i hi j hj eq
    by_contra different
    have apart : Disjoint (heights (if axis then S i else turn (S i)))
        (heights (if axis then S j else turn (S j))) := by
      cases axis
      · exact input.distinctX hi hj different
      · exact input.distinctY hi hj different
    change copyEndpoint axis false (S i) = copyEndpoint axis false (S j) at eq
    refine Set.disjoint_left.mp apart (copyEndpoint_mem_heights axis false (S i)) ?_
    rw [eq]
    exact copyEndpoint_mem_heights axis false (S j)
  have room : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ V, Metric.ball (p i) δ ⊆ interior P := by
    apply (Filter.eventually_all_finset V).2
    intro i hi
    obtain ⟨e, pos, sub⟩ := Metric.isOpen_iff.mp isOpen_interior (p i) (inside i hi (endpoint i))
    filter_upwards [Ioo_mem_nhdsGT pos] with δ near
    exact (Metric.ball_subset_ball near.2.le).trans sub
  have positive : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with δ near using near.1
  obtain ⟨δ, pos, contains, horizontal, vertical⟩ :=
    (positive.and (room.and ((marker_intervals_apart V x (distinct false)).and
      (marker_intervals_apart V y (distinct true))))).exists
  let H (i : ι) : Box ℝ := ⟨markerInterval (x i) δ, markerInterval (y i) δ⟩
  refine ⟨H, fun i hi => ?_, horizontal, vertical⟩
  refine ⟨?_, marker_box_near pos |>.trans (contains i hi), ?_⟩
  · exact ⟨by change x i - δ / 2 < x i + δ / 2; linarith,
      by change y i - δ / 2 < y i + δ / 2; linarith⟩
  · refine ⟨p i, endpoint i, ?_⟩
    change (x i - δ / 2 ≤ x i ∧ x i ≤ x i + δ / 2) ∧
      (y i - δ / 2 ≤ y i ∧ y i ≤ y i + δ / 2)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

end Lax610153Proofs
