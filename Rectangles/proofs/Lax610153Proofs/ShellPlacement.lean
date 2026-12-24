import Lax610153.Regions
import Lax610153.Spines
import Lax610153Proofs.ShellAxis
import Mathlib.Topology.Order.LeftRightNhds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open scoped Topology

/-- Enlarge both axes of a ranked rectangle using its original index. -/
noncomputable def shellBox {n : ℕ} (δ : ℝ) (R : Fin n → Box ℕ) (i : Fin n) : Box ℝ :=
  ⟨shellAxis δ i (R i).x, shellAxis δ i (R i).y⟩

private theorem shell_frame_margin {n : ℕ} {B : Box ℝ} {R : Fin n → Box ℕ}
    (size : proper B) (rectangles : ∀ i, proper (R i))
    (inside : ∀ i, closed (R i) ⊆ interior (boxSet B)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ i : Fin n,
      B.x.lo < ((R i).x.lo : ℝ) - e ∧ ((R i).x.hi : ℝ) + e < B.x.hi ∧
      B.y.lo < ((R i).y.lo : ℝ) - e ∧ ((R i).y.hi : ℝ) + e < B.y.hi := by
  have both (i : Fin n) :
      B.x.lo < ((R i).x.lo : ℝ) ∧ ((R i).x.hi : ℝ) < B.x.hi ∧
      B.y.lo < ((R i).y.lo : ℝ) ∧ ((R i).y.hi : ℝ) < B.y.hi := by
    have x : ((R i).x.lo : ℝ) ≤ (R i).x.hi :=
      Nat.cast_le.mpr (rectangles i).1.le
    have y : ((R i).y.lo : ℝ) ≤ (R i).y.hi :=
      Nat.cast_le.mpr (rectangles i).2.le
    have low : (((R i).x.lo : ℝ), ((R i).y.lo : ℝ)) ∈ interior (boxSet B) :=
      inside i ⟨⟨le_rfl,x⟩,⟨le_rfl,y⟩⟩
    have high : (((R i).x.hi : ℝ), ((R i).y.hi : ℝ)) ∈ interior (boxSet B) :=
      inside i ⟨⟨x,le_rfl⟩,⟨y,le_rfl⟩⟩
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at low high
    exact ⟨low.1.1,high.1.2,low.2.1,high.2.2⟩
  have locally : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i ∈ (Finset.univ : Finset (Fin n)),
      B.x.lo < ((R i).x.lo : ℝ) - e ∧ ((R i).x.hi : ℝ) + e < B.x.hi ∧
      B.y.lo < ((R i).y.lo : ℝ) - e ∧ ((R i).y.hi : ℝ) + e < B.y.hi := by
    apply (Filter.eventually_all_finset (Finset.univ : Finset (Fin n))).2
    intro i _
    obtain ⟨xl, xh, yl, yh⟩ := both i
    let mx := min (((R i).x.lo : ℝ) - B.x.lo) (B.x.hi - (R i).x.hi)
    let my := min (((R i).y.lo : ℝ) - B.y.lo) (B.y.hi - (R i).y.hi)
    have mxPos : 0 < mx := lt_min (sub_pos.mpr xl) (sub_pos.mpr xh)
    have myPos : 0 < my := lt_min (sub_pos.mpr yl) (sub_pos.mpr yh)
    filter_upwards [Ioo_mem_nhdsGT (lt_min mxPos myPos)] with e near
    obtain ⟨ex,ey⟩ := lt_min_iff.mp near.2
    obtain ⟨exl,exh⟩ := lt_min_iff.mp ex
    obtain ⟨eyl,eyh⟩ := lt_min_iff.mp ey
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have upperPos : (0 : ℝ) < min 1 (min (B.x.hi - B.x.lo) (B.y.hi - B.y.lo)) :=
    lt_min zero_lt_one (lt_min (sub_pos.mpr size.1) (sub_pos.mpr size.2))
  have short : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioo 0 (min 1 (min (B.x.hi - B.x.lo) (B.y.hi - B.y.lo))) :=
    Ioo_mem_nhdsGT upperPos
  obtain ⟨e, h, fit⟩ := (short.and locally).exists
  exact ⟨e,h.1,h.2.trans_le (min_le_left _ _),fun i => fit i (Finset.mem_univ i)⟩

/-- A common positive shell radius works for every ranked rectangle,
with room for the separate strict ordering of the perturbed endpoints. -/
theorem shell_placement {n : ℕ} {B : Box ℝ} {R : Fin n → Box ℕ}
    (size : proper B) (rectangles : ∀ i, proper (R i))
    (inside : ∀ i, closed (R i) ⊆ interior (boxSet B)) :
    ∃ δ : ℝ, 0 < δ ∧ 16*((n : ℝ)+1)*δ < 1 ∧
      ∀ i, boxSet (shellBox δ R i) ⊆ openBox B := by
  obtain ⟨e, ePos, eSmall, fit⟩ := shell_frame_margin size rectangles inside
  let K : ℝ := 16*((n : ℝ)+1)
  let δ := e / K
  have kPos : 0 < K := by dsimp [K]; positivity
  have pos : 0 < δ := div_pos ePos kPos
  have radius : K * δ = e := by
    change K * (e / K) = e
    rw [mul_comm, div_mul_cancel₀ e kPos.ne']
  have small : 16*((n : ℝ)+1)*δ < 1 := radius.trans_lt eSmall
  have bound : 4*((n : ℝ)+1)*δ ≤ e := by
    rw [← radius]
    apply mul_le_mul_of_nonneg_right _ pos.le
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨δ, pos, small, fun i z hz => ?_⟩
  obtain ⟨xl, xh, yl, yh⟩ := fit i
  obtain ⟨xlo, xhi⟩ := shell_axis_bound pos i (R i).x
  obtain ⟨ylo, yhi⟩ := shell_axis_bound pos i (R i).y
  change ((shellAxis δ i (R i).x).lo ≤ z.1 ∧ z.1 ≤ (shellAxis δ i (R i).x).hi) ∧
    ((shellAxis δ i (R i).y).lo ≤ z.2 ∧ z.2 ≤ (shellAxis δ i (R i).y).hi) at hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

end Lax610153Proofs
