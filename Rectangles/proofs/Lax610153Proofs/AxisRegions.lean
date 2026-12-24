import Lax610153Proofs.AxisMove
import Lax610153.Regions
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Region geometry under increasing changes of the two axes
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Schedules
open Lax610153.Ranking

/-- The plane map obtained by changing each coordinate independently. -/
noncomputable def axisMap (g h : ℝ ≃o ℝ) : Point ≃ₜ Point :=
  g.toHomeomorph.prodCongr h.toHomeomorph

@[simp] theorem axisMap_apply (g h : ℝ ≃o ℝ) (z : Point) :
    axisMap g h z = (g z.1, h z.2) :=
  rfl

@[simp] theorem axisMap_symm_apply (g h : ℝ ≃o ℝ) (z : Point) :
    (axisMap g h).symm z = (g.symm z.1, h.symm z.2) :=
  rfl

private theorem axis_image_undo (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g.symm h.symm '' (axisMap g h '' P) = P := by
  rw [Set.image_image]
  simp

theorem axis_image_interior (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' interior P = interior (axisMap g h '' P) :=
  (axisMap g h).image_interior P

theorem axis_image_closure (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' closure P = closure (axisMap g h '' P) :=
  (axisMap g h).image_closure P

theorem axis_image_frontier (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' frontier P = frontier (axisMap g h '' P) :=
  (axisMap g h).image_frontier P

theorem axis_box_image (g h : ℝ ≃o ℝ) (A : Box ℝ) :
    axisMap g h '' boxSet A =
      boxSet ⟨⟨g A.x.lo, g A.x.hi⟩, ⟨h A.y.lo, h A.y.hi⟩⟩ := by
  ext p
  constructor
  · rintro ⟨z, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨g.monotone hx.1, g.monotone hx.2⟩, ⟨h.monotone hy.1, h.monotone hy.2⟩⟩
  · rintro ⟨hx, hy⟩
    refine ⟨(axisMap g h).symm p, ?_, (axisMap g h).apply_symm_apply p⟩
    exact ⟨⟨g.le_iff_le.mp (by simpa using hx.1), g.le_iff_le.mp (by simpa using hx.2)⟩,
      ⟨h.le_iff_le.mp (by simpa using hy.1), h.le_iff_le.mp (by simpa using hy.2)⟩⟩

private theorem axis_region_forward (g h : ℝ ≃o ℝ) {P : Region} (reg : IsRegion P) :
    IsRegion (axisMap g h '' P) := by
  obtain ⟨k, A, properA, rfl⟩ := reg
  refine ⟨k, fun i => ⟨⟨g (A i).x.lo, g (A i).x.hi⟩, ⟨h (A i).y.lo, h (A i).y.hi⟩⟩,
    fun i => ⟨g.strictMono (properA i).1, h.strictMono (properA i).2⟩, ?_⟩
  rw [Set.image_iUnion]
  exact Set.iUnion_congr fun i => axis_box_image g h (A i)

theorem axis_region_iff (g h : ℝ ≃o ℝ) (P : Region) :
    IsRegion (axisMap g h '' P) ↔ IsRegion P := by
  constructor
  · intro reg
    simpa only [axis_image_undo] using axis_region_forward g.symm h.symm reg
  · exact axis_region_forward g h

private theorem offset_pullback (g : ℝ ≃o ℝ) (p : ℝ) (d : Bool)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ioo 0 η, ∃ u ∈ Set.Ioo 0 δ,
      g (offset p u d) = offset (g p) t d := by
  cases d
  · refine ⟨g p - g (p - δ), sub_pos.mpr (g.strictMono (sub_lt_self _ pos)), ?_⟩
    intro t ht
    let x := g.symm (g p - t)
    have value : g x = g p - t := g.apply_symm_apply _
    have lt : x < p := g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
    have gt : p - δ < x := g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
    refine ⟨p - x, ⟨sub_pos.mpr lt, by linarith⟩, ?_⟩
    simpa only [offset, Bool.false_eq_true, if_false, sub_sub_cancel] using value
  · refine ⟨g (p + δ) - g p, sub_pos.mpr (g.strictMono (lt_add_of_pos_right _ pos)), ?_⟩
    intro t ht
    let x := g.symm (g p + t)
    have value : g x = g p + t := g.apply_symm_apply _
    have lt : x < p + δ := g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
    have gt : p < x := g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
    refine ⟨x - p, ⟨sub_pos.mpr gt, by linarith⟩, ?_⟩
    simpa only [offset, if_true, add_sub_cancel] using value

private theorem axis_quadrant_forward (g h : ℝ ≃o ℝ) {P : Region} {p : Point}
    {right up : Bool} (q : quadrant P p right up) :
    quadrant (axisMap g h '' P) (axisMap g h p) right up := by
  obtain ⟨δ, pos, grab⟩ := q
  obtain ⟨η, ηpos, xpull⟩ := offset_pullback g p.1 right pos
  obtain ⟨θ, θpos, ypull⟩ := offset_pullback h p.2 up pos
  refine ⟨min η θ, lt_min ηpos θpos, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, eqx⟩ := xpull x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  obtain ⟨v, hv, eqy⟩ := ypull y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  exact ⟨_, grab u hu v hv, Prod.ext eqx eqy⟩

theorem axis_quadrant_iff (g h : ℝ ≃o ℝ) (P : Region) (p : Point) (right up : Bool) :
    quadrant (axisMap g h '' P) (axisMap g h p) right up ↔ quadrant P p right up := by
  constructor
  · intro q
    have back := axis_quadrant_forward g.symm h.symm q
    rw [axis_image_undo] at back
    simpa using back
  · exact axis_quadrant_forward g h

theorem axis_corners (g h : ℝ ≃o ℝ) (P : Region) :
    corners (axisMap g h '' P) = (fun z : Point × Bool => (axisMap g h z.1, z.2)) '' corners P := by
  have pointwise (z : Point × Bool) :
      (axisMap g h z.1, z.2) ∈ corners (axisMap g h '' P) ↔ z ∈ corners P := by
    simp only [corners, Set.mem_ofPred_eq, axis_quadrant_iff]
  ext z
  constructor
  · intro hz
    let y : Point × Bool := ((axisMap g h).symm z.1, z.2)
    have eq : (axisMap g h y.1, y.2) = z := Prod.ext ((axisMap g h).apply_symm_apply z.1) rfl
    exact ⟨y, (pointwise y).mp (eq.symm ▸ hz), eq⟩
  · rintro ⟨y, hy, rfl⟩
    exact (pointwise y).mpr hy

/-- Strictly increasing axis changes preserve both incidences of an
opposite-sector point contact and therefore preserve boundary complexity. -/
theorem axis_sides (g h : ℝ ≃o ℝ) (P : Region) :
    sides (axisMap g h '' P) = sides P := by
  rw [sides, sides, axis_corners, Set.ncard_image_of_injective]
  intro z w eq
  have same : (axisMap g h z.1, z.2) = (axisMap g h w.1, w.2) := eq
  have second := congrArg (fun p : Point × Bool => p.2) same
  exact Prod.ext ((axisMap g h).injective (congrArg Prod.fst same)) second

theorem axis_disk_iff (g h : ℝ ≃o ℝ) (P : Region) :
    IsDisk (axisMap g h '' P) ↔ IsDisk P := by
  have forward (u v : ℝ ≃o ℝ) (Q : Region) (disk : IsDisk Q) :
      IsDisk (axisMap u v '' Q) := by
    obtain ⟨reg, γ, cont, close, inj, exactFrontier⟩ := disk
    refine ⟨(axis_region_iff u v Q).mpr reg, axisMap u v ∘ γ,
      (axisMap u v).continuous.comp_continuousOn cont, congrArg (axisMap u v) close, ?_, ?_⟩
    · exact fun _ hx _ hy eq => inj hx hy ((axisMap u v).injective eq)
    · calc
        (axisMap u v ∘ γ) '' Set.Icc 0 1 = axisMap u v '' (γ '' Set.Icc 0 1) :=
          (Set.image_image (axisMap u v) γ (Set.Icc (0 : ℝ) 1)).symm
        _ = frontier (axisMap u v '' Q) := by rw [exactFrontier, axis_image_frontier]
  exact ⟨fun disk => by simpa only [axis_image_undo] using forward g.symm h.symm _ disk,
    forward g h P⟩

/-- A single positive tolerance protects finitely many fixed compact
subsets when all the enclosing regions move by the same homeomorphism. -/
theorem compact_containment_after_motion {ι : Type} (F : Finset ι) (K P : ι → Region)
    (compact : ∀ i ∈ F, IsCompact (K i)) (inside : ∀ i ∈ F, K i ⊆ interior (P i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Point ≃ₜ Point, (∀ p, dist (f p) p < ε) →
      ∀ i ∈ F, K i ⊆ interior (f '' P i) := by
  classical
  have room (i : ι) (hi : i ∈ F) := (compact i hi).exists_thickening_subset_open isOpen_interior (inside i hi)
  choose! ρ positive protect using room
  by_cases ne : F.Nonempty
  · obtain ⟨i, hi, minRadius⟩ := F.exists_min_image ρ ne
    refine ⟨ρ i, positive i hi, ?_⟩
    intro f small j hj p hp
    have near : f.symm p ∈ Metric.ball p (ρ j) := by
      rw [Metric.mem_ball, dist_comm]
      have bound := small (f.symm p)
      rw [f.apply_symm_apply] at bound
      exact bound.trans_le (minRadius j hj)
    have hin := protect j hj (Metric.ball_subset_thickening hp _ near)
    rw [← f.image_interior]
    exact ⟨f.symm p, hin, f.apply_symm_apply p⟩
  · exact ⟨1, zero_lt_one, fun _ _ i hi => (ne ⟨i, hi⟩).elim⟩

/-- Move two finite sets of interior coordinates away from the excluded
lines while preserving the frame and designated compact containments. -/
theorem axis_move_inside_frame {ι : Type} {B : Box ℝ} (size : proper B)
    (X Y : Finset ℝ) (hx : ∀ x ∈ X, x ∈ Set.Ioo B.x.lo B.x.hi)
    (hy : ∀ y ∈ Y, y ∈ Set.Ioo B.y.lo B.y.hi)
    {E G : Set ℝ} (ex : E.Countable) (ey : G.Countable)
    (F : Finset ι) (K P : ι → Region) (compact : ∀ i ∈ F, IsCompact (K i))
    (inside : ∀ i ∈ F, K i ⊆ interior (P i)) :
    ∃ g h : ℝ ≃o ℝ, piecewise g ∧ piecewise h ∧
      (∀ x ∉ Set.Ioo B.x.lo B.x.hi, g x = x) ∧ (∀ y ∉ Set.Ioo B.y.lo B.y.hi, h y = y) ∧
      (∀ x ∈ X, g x ∉ E) ∧ (∀ y ∈ Y, h y ∉ G) ∧
      axisMap g h '' boxSet B = boxSet B ∧
      ∀ i ∈ F, K i ⊆ interior (axisMap g h '' P i) := by
  obtain ⟨ε, pos, retains⟩ := compact_containment_after_motion F K P compact inside
  obtain ⟨g, _, ga, gf, gm, gx⟩ := axis_perturbation size.1 pos X hx E ex
  obtain ⟨h, _, ha, hf, hm, gy⟩ := axis_perturbation size.2 pos Y hy G ey
  refine ⟨g, h, ga, ha, gf, hf, gx, gy, ?_, ?_⟩
  · rw [axis_box_image, gf _ (fun h => h.1.false), gf _ (fun h => h.2.false),
      hf _ (fun h => h.1.false), hf _ (fun h => h.2.false)]
  · apply retains (axisMap g h)
    intro p
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨by simpa only [axisMap_apply, Real.dist_eq] using gm p.1,
      by simpa only [axisMap_apply, Real.dist_eq] using hm p.2⟩

end Lax610153Proofs
