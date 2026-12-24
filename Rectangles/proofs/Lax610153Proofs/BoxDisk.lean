import Lax610153Proofs.AxisRegions
import Mathlib.Algebra.Order.GroupWithZero.OrderIso

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking

private noncomputable def ramp (t : ℝ) : ℝ := min (max t 0) 1

private theorem ramp_zero {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, max_eq_right h, min_eq_left zero_le_one]

private theorem ramp_one {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_right (h.trans (le_max_left _ _))]

private theorem ramp_middle {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : ramp t = t := by
  rw [ramp, max_eq_left lo, min_eq_left hi]

private theorem continuous_ramp : Continuous ramp :=
  (continuous_id.max continuous_const).min continuous_const

private noncomputable def squareLoop (t : ℝ) : Point :=
  (ramp t - ramp (t-2), ramp (t-1) - ramp (t-3))

private theorem continuous_squareLoop : Continuous squareLoop := by
  have ht (c : ℝ) : Continuous (fun t : ℝ => t-c) := continuous_id.sub continuous_const
  exact (continuous_ramp.sub (continuous_ramp.comp (ht 2))).prodMk
    ((continuous_ramp.comp (ht 1)).sub (continuous_ramp.comp (ht 3)))

private theorem loop_bottom {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) : squareLoop t = (t,0) := by
  rw [squareLoop, ramp_middle lo hi, ramp_zero (show t-2 ≤ 0 by linarith),
    ramp_zero (show t-1 ≤ 0 by linarith), ramp_zero (show t-3 ≤ 0 by linarith)]
  simp

private theorem loop_right {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 2) : squareLoop t = (1,t-1) := by
  rw [squareLoop, ramp_one lo, ramp_zero (show t-2 ≤ 0 by linarith),
    ramp_middle (show 0 ≤ t-1 by linarith) (show t-1 ≤ 1 by linarith),
    ramp_zero (show t-3 ≤ 0 by linarith)]
  simp

private theorem loop_top {t : ℝ} (lo : 2 ≤ t) (hi : t ≤ 3) : squareLoop t = (3-t,1) := by
  rw [squareLoop, ramp_one (show 1 ≤ t by linarith),
    ramp_middle (show 0 ≤ t-2 by linarith) (show t-2 ≤ 1 by linarith),
    ramp_one (show 1 ≤ t-1 by linarith), ramp_zero (show t-3 ≤ 0 by linarith)]
  exact Prod.ext (by ring) (sub_zero _)

private theorem loop_left {t : ℝ} (lo : 3 ≤ t) (hi : t ≤ 4) : squareLoop t = (0,4-t) := by
  rw [squareLoop, ramp_one (show 1 ≤ t by linarith), ramp_one (show 1 ≤ t-2 by linarith),
    ramp_one (show 1 ≤ t-1 by linarith),
    ramp_middle (show 0 ≤ t-3 by linarith) (show t-3 ≤ 1 by linarith)]
  exact Prod.ext (sub_self _) (by ring)

private noncomputable def squareTime (p : Point) : ℝ :=
  if p.2 = 0 ∧ p.1 < 1 then p.1
  else if p.1 = 1 ∧ p.2 < 1 then p.2+1
  else if p.2 = 1 ∧ 0 < p.1 then 3-p.1
  else 4-p.2

private theorem time_of_squareLoop {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 4) :
    squareTime (squareLoop t) = t := by
  obtain ⟨lo,hi⟩ := ht
  by_cases first : t < 1
  · rw [loop_bottom lo first.le]
    simp [squareTime, first]
  have first' : 1 ≤ t := le_of_not_gt first
  by_cases second : t < 2
  · rw [loop_right first' second.le]
    simp [squareTime, (show t-1 < 1 by linarith)]
  have second' : 2 ≤ t := le_of_not_gt second
  by_cases third : t < 3
  · rw [loop_top second' third.le]
    simp [squareTime, (show 0 < 3-t by linarith)]
  have third' : 3 ≤ t := le_of_not_gt third
  rw [loop_left third' hi.le]
  simp [squareTime, (show 4-t ≠ 0 by linarith)]

private def unitSquare : Box ℝ := ⟨⟨0,1⟩,⟨0,1⟩⟩

private theorem square_frontier : squareLoop '' Set.Icc 0 4 = frontier (boxSet unitSquare) := by
  change squareLoop '' Set.Icc 0 4 = frontier (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨lo,hi⟩ := ht
    by_cases first : t ≤ 1
    · rw [loop_bottom lo first]
      exact Or.inl ⟨⟨lo,first⟩, by simp⟩
    have first' : 1 ≤ t := (lt_of_not_ge first).le
    by_cases second : t ≤ 2
    · rw [loop_right first' second]
      exact Or.inr ⟨by simp, ⟨by linarith,by linarith⟩⟩
    have second' : 2 ≤ t := (lt_of_not_ge second).le
    by_cases third : t ≤ 3
    · rw [loop_top second' third]
      exact Or.inl ⟨⟨by linarith,by linarith⟩, by simp⟩
    · rw [loop_left (lt_of_not_ge third).le hi]
      exact Or.inr ⟨by simp, ⟨by linarith,by linarith⟩⟩
  · rintro ⟨x,y⟩ (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨x,⟨hx.1,hx.2.trans (by norm_num)⟩,loop_bottom hx.1 hx.2⟩
      · obtain rfl := Set.mem_singleton_iff.mp hy
        have lo : 2 ≤ 3-x := by linarith [hx.2]
        have hi : 3-x ≤ 3 := by linarith [hx.1]
        refine ⟨3-x,⟨by linarith,by linarith⟩,?_⟩
        rw [loop_top lo hi]
        exact Prod.ext (by ring) rfl
    · rcases Set.mem_insert_iff.mp hx with rfl | hx
      · have lo : 3 ≤ 4-y := by linarith [hy.2]
        have hi : 4-y ≤ 4 := by linarith [hy.1]
        refine ⟨4-y,⟨by linarith,hi⟩,?_⟩
        rw [loop_left lo hi]
        exact Prod.ext rfl (by ring)
      · obtain rfl := Set.mem_singleton_iff.mp hx
        have lo : 1 ≤ y+1 := by linarith [hy.1]
        have hi : y+1 ≤ 2 := by linarith [hy.2]
        refine ⟨y+1,⟨by linarith,by linarith⟩,?_⟩
        rw [loop_right lo hi]
        exact Prod.ext rfl (by ring)

private theorem unit_disk : IsDisk (boxSet unitSquare) := by
  have reg : IsRegion (boxSet unitSquare) := by
    refine ⟨1,fun _ => unitSquare,fun _ => ⟨zero_lt_one,zero_lt_one⟩,?_⟩
    exact (Set.iUnion_const (ι := Fin 1) (boxSet unitSquare)).symm
  let speed (t : ℝ) := 4*t
  have timeCont : Continuous speed := continuous_const.mul continuous_id
  refine ⟨reg, squareLoop ∘ speed, (continuous_squareLoop.comp timeCont).continuousOn, ?_, ?_, ?_⟩
  · change squareLoop (4*0) = squareLoop (4*1)
    rw [mul_zero, mul_one, loop_bottom le_rfl zero_le_one, loop_left (by norm_num) le_rfl]
    norm_num
  · intro t ht u hu heq
    have ht' : speed t ∈ Set.Ico 0 4 := by
      exact ⟨by dsimp [speed]; linarith [ht.1],by dsimp [speed]; linarith [ht.2]⟩
    have hu' : speed u ∈ Set.Ico 0 4 := by
      exact ⟨by dsimp [speed]; linarith [hu.1],by dsimp [speed]; linarith [hu.2]⟩
    have eq := (time_of_squareLoop ht').symm.trans ((congrArg squareTime heq).trans (time_of_squareLoop hu'))
    dsimp [speed] at eq
    linarith
  · have interval : speed '' Set.Icc 0 1 = Set.Icc 0 4 := by
      apply Set.Subset.antisymm
      · rintro _ ⟨t,ht,rfl⟩
        exact ⟨by dsimp [speed]; linarith [ht.1],by dsimp [speed]; linarith [ht.2]⟩
      · intro t ht
        refine ⟨t/4,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
        dsimp [speed]
        ring
    calc
      (squareLoop ∘ speed) '' Set.Icc 0 1 = squareLoop '' (speed '' Set.Icc 0 1) :=
        (Set.image_image squareLoop speed (Set.Icc 0 1)).symm
      _ = _ := by rw [interval, square_frontier]

/-- A proper closed box is a disk, with the boundary traced once around
its four sides by affine reparametrization of the unit square path. -/
theorem box_disk {B : Box ℝ} (size : proper B) : IsDisk (boxSet B) := by
  let g : ℝ ≃o ℝ :=
    (OrderIso.mulRight₀ (B.x.hi-B.x.lo) (sub_pos.mpr size.1)).trans (OrderIso.addRight B.x.lo)
  let h : ℝ ≃o ℝ :=
    (OrderIso.mulRight₀ (B.y.hi-B.y.lo) (sub_pos.mpr size.2)).trans (OrderIso.addRight B.y.lo)
  have g0 : g 0 = B.x.lo := by
    change 0*(B.x.hi-B.x.lo)+B.x.lo = B.x.lo
    ring
  have g1 : g 1 = B.x.hi := by
    change 1*(B.x.hi-B.x.lo)+B.x.lo = B.x.hi
    ring
  have h0 : h 0 = B.y.lo := by
    change 0*(B.y.hi-B.y.lo)+B.y.lo = B.y.lo
    ring
  have h1 : h 1 = B.y.hi := by
    change 1*(B.y.hi-B.y.lo)+B.y.lo = B.y.hi
    ring
  have eq : axisMap g h '' boxSet unitSquare = boxSet B := by
    rw [axis_box_image]
    change boxSet ⟨⟨g 0,g 1⟩,⟨h 0,h 1⟩⟩ = boxSet B
    rw [g0,g1,h0,h1]
  exact eq ▸ (axis_disk_iff g h (boxSet unitSquare)).mpr unit_disk

end Lax610153Proofs
