import Lax610153.Pieces
import Lax610153Proofs.ProvisionalOrder
import Lax610153Proofs.StickCut
import Lax610153Proofs.ContactOff
import Lax610153Proofs.SweepSlice

/-!
# Sweeping a perpendicular chain
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}
variable {o l r : Point} {a : Dir} {v : Bool}
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
variable {u : Stroke} {f : ℝ ≃o ℝ}
open Lax610153.Pieces

theorem bent_positive (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (both : ∀ v, HasAxis M (labelsOf (L R)) v)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r) : 0 < l.1 ∧ 0 < l.2 := by
  obtain ⟨z,⟨Q,hq,d,hd,rfl⟩,eq⟩ := shape.least.1
  have labs := at_label_pair c ne hc hr hq
  have off (v : Bool) : coord (corner Q d) v ≠ coord o v := by
    obtain ⟨x,ax⟩ := both v
    rw [← axes v x ax]
    exact contact_off_axes c ne (regular_sub hc hq) (by rw [← labs]; exact both)
      hd (by rw [← labs]; exact ax)
  have nz (x y : ℝ) (b : Bool) (neq : x ≠ y) : rel y b x ≠ 0 := by
    cases b
    · exact sub_ne_zero.mpr (Ne.symm neq)
    · exact sub_ne_zero.mpr neq
  refine ⟨lt_of_le_of_ne shape.positive.1 ?_,lt_of_le_of_ne shape.positive.2 ?_⟩
  · rw [← eq]
    exact Ne.symm (nz _ _ _ (off true))
  · rw [← eq]
    exact Ne.symm (nz _ _ _ (off false))

theorem bent_prefix (shape : Bent C L o a l r) (pos : 0 < l.1 ∧ 0 < l.2)
    (f : ℝ ≃o ℝ) (t : ℝ) :
    band l (window l r f t) = closure (interior (chart o a '' area C ∩ anchored (window l r f t))) := by
  obtain ⟨hl,hr⟩ := (window_properties shape.proper.le f).2.1 t
  have inc : l.1 ≤ (window l r f t).1 ∧ l.2 ≤ (window l r f t).2 := hl
  rw [shape.exact_image,← band_regular shape.positive shape.proper.le shape.outer]
  exact prefix_box hl hr shape.positive ⟨pos.1.trans_le inc.1,pos.2.trans_le inc.2⟩

theorem actual_cut_event (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (held : supported w.tip x (area C))
    (passed : passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)) (t : ℝ) :
    arm w.tip x ∩ moving o a l r f t =
      if t = event f (sideOf w) (baseCoord o a w) then arm w.tip x else ∅ := by
  obtain ⟨mid,_,tip,eq,inside⟩ := projected_arm c ne hc hr axes shape hw iw bx held
  have h := stick_cut f mid tip inside passed t
  apply Set.image_injective.mpr (chart_inj o a)
  unfold moving
  rw [Set.image_inter_preimage,eq,← h]
  split <;> simp [eq]

theorem bent_schedule (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r) (affine : formulas f)
    (passed : ∀ w ∈ carried M E C, passes f (sideOf w) (baseCoord o a w) (tipHeight o a w))
    (distinct : Set.InjOn (fun w => event f (sideOf w) (baseCoord o a w)) (carried M E C)) :
    Schedule M E C (ports C M) (fun w => event f (sideOf w) (baseCoord o a w))
      (clock o a f) (moving o a l r f) := by
  refine ⟨fun i _ => clock_law o a f affine i,distinct,?_,?_,?_⟩
  · intro t z hz
    exact (chart_interior shape.region z).mpr hz.1
  · intro w hw iw x bx held t
    exact actual_cut_event c ne hc hr axes shape hw iw bx held
      (passed w ⟨hw,iw,x,bx,held⟩) t
  · intro w h i hi lab
    have dir := tooth_direction c.spines ⟨in_plan c h.1,h.2.1⟩ hi.1 lab.symm
    have ve : (!i.bar.vertical) = sideOf w := (Bool.eq_not_of_ne dir).symm
    simp only [clock,ve,baseCoord]

end Lax610153Proofs
