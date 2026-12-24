import Lax610153Proofs.TimeCopy
import Lax610153Proofs.ActualArms
import Lax610153Proofs.SweepOrder
import Lax610153Proofs.ClockLaws
import Lax610153Proofs.LinearPieces

/-!
# Merge the actual supported arms
The unused lower margins here only provide a nonempty interpolation
interval when one port is absent. The sweep itself is clamped to the
original limits.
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

theorem provisional_order (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r) :
    ∃ f : ℝ ≃o ℝ, formulas f ∧ piecewise f ∧
      (∀ w ∈ carried M E C, passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)) ∧
      Set.InjOn (fun w => event f (sideOf w) (baseCoord o a w)) (carried M E C) := by
  classical
  let H := carried M E C
  have fin : H.Finite := (drawn_info c.done.1).1.subset fun _ h => h.1
  let I (v : Bool) := (fin.sep (fun w => sideOf w = v)).toFinset
  have mem (w : Stroke) (v : Bool) : w ∈ I v ↔ w ∈ H ∧ sideOf w = v :=
    Set.Finite.mem_toFinset _
  let b := baseCoord o a
  let h := tipHeight o a
  have safe (v) (w) (hw : w ∈ I v) :
      b w ∈ Set.Ioo (coord l v - 1) (coord r v) ∧ h w < coord r (!v) := by
    obtain ⟨⟨hwE,iw,x,bx,hold⟩,rfl⟩ := (mem w v).mp hw
    obtain ⟨mid,_,lt,_⟩ := projected_arm c ne hc hr axes shape hwE iw bx hold
    exact ⟨⟨lt_trans (sub_lt_self _ zero_lt_one) mid.1,mid.2⟩,lt⟩
  have inj (v) : Set.InjOn b (I v) := by
    intro i hi j hj eq
    obtain ⟨u,di⟩ := (mem i v).mp hi
    obtain ⟨w,dj⟩ := (mem j v).mp hj
    exact projected_inj c ne hc u w (di.trans dj.symm) eq
  have sep (i) (hi : i ∈ I true) (j) (hj : j ∈ I false) : h i < b j ∨ h j < b i := by
    obtain ⟨u,di⟩ := (mem i true).mp hi
    obtain ⟨w,dj⟩ := (mem j false).mp hj
    exact separated_sticks c ne hc hr axes shape u w di dj
  have lt : l.1 ≤ r.1 ∧ l.2 ≤ r.2 := shape.proper.le
  obtain ⟨g,mono,onto,_,bottom,left,distinct,S,pieces⟩ :=
    sweep_order (I true) (I false) b h b h
      ((sub_lt_self _ zero_lt_one).trans_le lt.1)
      ((sub_lt_self _ zero_lt_one).trans_le lt.2)
      (safe true) (safe false) (inj true) (inj false) sep
  obtain ⟨f,eq,cont,_⟩ := sweep_iso g mono onto
  have affine : formulas f := by
    refine ⟨S,fun t => ?_⟩
    obtain ⟨p,hp,m,fit⟩ := pieces t
    exact ⟨p,hp,m.ne',(eq t).trans fit⟩
  refine ⟨f,affine,affine_pieces cont affine,?_,?_⟩
  · intro w hw
    cases v : sideOf w
    · change f (h w) < b w
      rw [eq]
      exact left w ((mem w false).mpr ⟨hw,v⟩)
    · change h w < f (b w)
      rw [eq]
      exact bottom w ((mem w true).mpr ⟨hw,v⟩)
  · have diff (i j) (hi : i ∈ H) (hj : j ∈ H) (vi : sideOf i = true)
        (vj : sideOf j = false) (e : b i = f.symm (b j)) : False := by
      apply distinct i ((mem i true).mpr ⟨hi,vi⟩) j ((mem j false).mpr ⟨hj,vj⟩)
      rw [← eq, e, f.apply_symm_apply]
    intro i hi j hj same
    change event f (sideOf i) (b i) = event f (sideOf j) (b j) at same
    cases vi : sideOf i <;> cases vj : sideOf j <;> rw [vi,vj] at same
    · exact projected_inj c ne hc hi hj (vi.trans vj.symm) (f.symm.injective same)
    · exact (diff j i hj hi vj vi same.symm).elim
    · exact (diff i j hi hj vi vj same).elim
    · exact projected_inj c ne hc hi hj (vi.trans vj.symm) same

end Lax610153Proofs
