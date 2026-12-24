import Lax610153Proofs.AxisRegions

/-!
# Joint motion of earlier slabs and marks

Revised TeX lines 815–822 move the earlier corners and slab regions together.
The same displacement bound keeps the earlier marks in their original open
components and the surviving compact subsets inside the moved slabs.
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Schedules

/-- A common pair of increasing piecewise affine axis maps fixes the frame,
avoids the excluded lines at the chosen points, and respects both kinds
of prescribed containment. -/
theorem joint_motion {ι κ : Type} {B : Box ℝ} (size : proper B)
    (E : Finset Point) (insideE : ∀ p ∈ E, p ∈ interior (boxSet B))
    {Z : Set ℝ} (count : Z.Countable)
    (F : Finset ι) (K P : ι → Region)
    (compact : ∀ i ∈ F, IsCompact (K i)) (inside : ∀ i ∈ F, K i ⊆ interior (P i))
    (L : Finset κ) (a : κ → Point) (O : κ → Region)
    (opened : ∀ i ∈ L, IsOpen (O i)) (inO : ∀ i ∈ L, a i ∈ O i) :
    ∃ g h : ℝ ≃o ℝ, piecewise g ∧ piecewise h ∧ axisMap g h '' boxSet B = boxSet B ∧
      (∀ p ∈ E, (axisMap g h p).1 ∉ Z ∧ (axisMap g h p).2 ∉ Z) ∧
      (∀ i ∈ F, K i ⊆ interior (axisMap g h '' P i)) ∧
      (∀ i ∈ L, axisMap g h (a i) ∈ O i) := by
  classical
  obtain ⟨ε, positiveε, retain⟩ := compact_containment_after_motion F K P compact inside
  have ball (i : κ) (hi : i ∈ L) :
      ∃ δ : ℝ, 0 < δ ∧ Metric.ball (a i) δ ⊆ O i :=
    Metric.isOpen_iff.mp (opened i hi) (a i) (inO i hi)
  choose! δ positiveδ protect using ball
  have uniform : ∃ η : ℝ, 0 < η ∧ ∀ i ∈ L, η ≤ δ i := by
    by_cases nonempty : L.Nonempty
    · obtain ⟨i, hi, least⟩ := L.exists_min_image δ nonempty
      exact ⟨δ i, positiveδ i hi, least⟩
    · exact ⟨1, zero_lt_one, fun i hi => (nonempty ⟨i, hi⟩).elim⟩
  obtain ⟨η, positiveη, markRoom⟩ := uniform
  let radius := min ε η
  have positive : 0 < radius := lt_min positiveε positiveη
  let X := E.image Prod.fst
  let Y := E.image Prod.snd
  have inFrame (p : Point) (hp : p ∈ E) :
      p.1 ∈ Set.Ioo B.x.lo B.x.hi ∧ p.2 ∈ Set.Ioo B.y.lo B.y.hi := by
    simpa only [boxSet, interior_prod_eq, interior_Icc, Set.mem_prod] using insideE p hp
  have hx : ∀ x ∈ X, x ∈ Set.Ioo B.x.lo B.x.hi := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (inFrame p hp).1
  have hy : ∀ y ∈ Y, y ∈ Set.Ioo B.y.lo B.y.hi := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (inFrame p hp).2
  obtain ⟨g, _, pieceG, fixedG, closeG, avoidsG⟩ := axis_perturbation size.1 positive X hx Z count
  obtain ⟨h, _, pieceH, fixedH, closeH, avoidsH⟩ := axis_perturbation size.2 positive Y hy Z count
  have close (p : Point) : dist (axisMap g h p) p < radius := by
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨by simpa only [axisMap_apply, Real.dist_eq] using closeG p.1,
      by simpa only [axisMap_apply, Real.dist_eq] using closeH p.2⟩
  refine ⟨g, h, pieceG, pieceH, ?_, ?_, ?_, ?_⟩
  · rw [axis_box_image, fixedG _ (fun h => h.1.false), fixedG _ (fun h => h.2.false),
      fixedH _ (fun h => h.1.false), fixedH _ (fun h => h.2.false)]
  · intro p hp
    exact ⟨avoidsG p.1 (Finset.mem_image_of_mem _ hp), avoidsH p.2 (Finset.mem_image_of_mem _ hp)⟩
  · exact retain (axisMap g h) fun p => (close p).trans_le (min_le_left ε η)
  · intro i hi
    exact protect i hi (Metric.mem_ball.mpr
      ((close (a i)).trans_le ((min_le_right ε η).trans (markRoom i hi))))

end Lax610153Proofs
