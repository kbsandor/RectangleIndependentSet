import Lax610153.Schedules
import Lax610153Proofs.BentChain
import Lax610153Proofs.NormalizeArm
import Lax610153Proofs.PortBounds
import Lax610153Proofs.CarriedInj

/-!
# Geometry of the original arms in a reflected panel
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

theorem arm_port (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L))
    (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (held : supported w.tip x (area C)) :
    ∃ i ∈ ports C M, i.label = w.tip.rod.label ∧ i.bar.vertical = !sideOf w ∧
      x = i.bar.level ∧ w.tip.rod.bar.level ∈ interior (port C i) := by
  obtain ⟨i,hi,lab,mid,eq⟩ := supported_at_port c ne hc hw iw bx held
  have dir := tooth_direction c.spines ⟨in_plan c hw,iw⟩ hi.1 lab.symm
  have axis := (along_cross eq).resolve_left (fun h => dir h.1.symm)
  exact ⟨i,hi,lab,Bool.eq_not_of_ne (Ne.symm dir),axis,mid⟩

theorem projected_arm (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r)
    (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (held : supported w.tip x (area C)) :
    baseCoord o a w ∈ Set.Ioo (coord l (sideOf w)) (coord r (sideOf w)) ∧
    0 < tipHeight o a w ∧ tipHeight o a w < coord r (!sideOf w) ∧
    chart o a '' arm w.tip x = stick (sideOf w) (baseCoord o a w) (tipHeight o a w) ∧
    stick (sideOf w) (baseCoord o a w) (tipHeight o a w) ⊆ interior (band l r) := by
  obtain ⟨i,hi,_,iv,level,mid⟩ := arm_port c ne hc hw iw bx held
  have base : x = coord o (!sideOf w) :=
    level.trans (axes _ _ ⟨_,port_label c ne hc hi hr,i,hi.1,rfl,iv,rfl⟩)
  have port := port_bounds c ne hc shape hi mid
  have v : (!i.bar.vertical) = sideOf w := by rw [iv,Bool.not_not]
  dsimp only at port
  rw [v] at port
  have inside : chart o a '' arm w.tip x ⊆ interior (band l r) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (chart_interior shape.region p).mp (held.1 hp)
  obtain ⟨pos,lt,eq⟩ := normalized_arm base (arm_base_inside c hw iw bx) inside
  exact ⟨port,pos,lt,eq,eq ▸ inside⟩

theorem separated_sticks (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (shape : Bent C L o a l r)
    (hw : w ∈ carried M E C) (hu : u ∈ carried M E C) (wv : sideOf w = true)
    (uv : sideOf u = false) :
    tipHeight o a w < baseCoord o a u ∨ tipHeight o a u < baseCoord o a w := by
  obtain ⟨hw,iw,x,bx,held⟩ := hw
  obtain ⟨hu,iu,y,by',hold⟩ := hu
  obtain ⟨b,_,_,eq,_⟩ := projected_arm c ne hc hr axes shape hw iw bx held
  obtain ⟨d,_,_,eq',_⟩ := projected_arm c ne hc hr axes shape hu iu by' hold
  rw [wv] at b eq
  rw [uv] at d eq'
  by_contra! no
  let p := (baseCoord o a w,baseCoord o a u)
  have pw : p ∈ chart o a '' arm w.tip x := by
    rw [eq]
    exact ⟨_,⟨shape.positive.2.trans_lt d.1,no.1⟩,rfl⟩
  have pu : p ∈ chart o a '' arm u.tip y := by
    rw [eq']
    exact ⟨_,⟨shape.positive.1.trans_lt b.1,no.2⟩,rfl⟩
  obtain ⟨q,hq,h1⟩ := pw
  obtain ⟨z,hz,h2⟩ := pu
  have qp := chart_inj o a (h1.trans h2.symm)
  subst z
  have same := arm_unique c hw hu iw iu bx by' hq hz
  exact (by decide : true ≠ false) (wv.symm.trans ((congrArg sideOf same).trans uv))

theorem projected_inj (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L))
    (hw : w ∈ carried M E C) (hu : u ∈ carried M E C) (dir : sideOf w = sideOf u)
    (eq : baseCoord o a w = baseCoord o a u) : w = u := by
  apply carried_injective c ne hc hw hu dir
  unfold baseCoord at eq
  rw [dir] at eq
  cases test : sign a (sideOf u) <;> simpa [rel,test] using eq

end Lax610153Proofs
