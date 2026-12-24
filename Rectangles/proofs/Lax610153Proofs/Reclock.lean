import Lax610153Proofs.ArmCoordinates
import Lax610153Proofs.MotionSupport
import Lax610153Proofs.PastCoverage

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.Subdivision

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}

private theorem matching_axes {b n : Motion}
    (hk : K ∈ N.U) (hi : i ∈ N.P K) (hj : j ∈ N.P K) (diff : i ≠ j)
    (p : ∃ w, (!sideOf w) = i.bar.vertical ∧ b.fits w i.bar.level ∧ n.fits w i.bar.level)
    (q : ∃ w, (!sideOf w) = j.bar.vertical ∧ b.fits w j.bar.level ∧ n.fits w j.bar.level) :
    (∃ v l r d e l' r' d' e', b = Motion.flat v l r d e ∧ n = Motion.flat v l' r' d' e') ∨
    (∃ o a l r f l' r' g, b = Motion.bent o a l r f ∧ n = Motion.bent o a l' r' g) := by
  obtain ⟨w,d,h,k⟩ := p
  obtain ⟨u,d',h',k'⟩ := q
  have sep (o : Point) (y : i.bar.level = coord o (!sideOf w))
      (z : j.bar.level = coord o (!sideOf u)) : (!sideOf w) ≠ (!sideOf u) := by
    intro eq
    have level : i.bar.level = j.bar.level := y.trans (eq ▸ z.symm)
    have parallel := d.symm.trans (eq.trans d')
    apply no_parallel (N.plan.diagram.generic i
      (N.plan.spines.sub (N.til.portData K hk i hi).1) j
      (N.plan.spines.sub (N.til.portData K hk j hj).1) diff) parallel 0 0
    simp only [along,level,parallel]
  have flat {v : Bool} (e : sideOf w = !v) (f : sideOf u = !v) :
      (!sideOf w) = (!sideOf u) := congrArg Bool.not (e.trans f.symm)
  cases b with
  | flat v l r a t =>
    cases n with
    | flat v' l' r' a' t' =>
      have : v = v' := by simpa only [Bool.not_not] using congrArg Bool.not (h.1.symm.trans k.1)
      subst v'
      exact Or.inl ⟨_,_,_,_,_,_,_,_,_,rfl,rfl⟩
    | bent o => exact (sep o k.1 k'.1 (flat h.1 h'.1)).elim
  | bent o a l r f =>
    cases n with
    | flat => exact (sep o h.1 h'.1 (flat k.1 k'.1)).elim
    | bent o' a' l' r' g =>
      have both (v : Bool) : coord o v = coord o' v ∧ sign a v = sign a' v := by
        have cases' : v = (!sideOf w) ∨ v = (!sideOf u) := by
          exact (show ∀ a b v : Bool, a ≠ b → v = a ∨ v = b by decide) _ _ v (sep o h.1 h'.1)
        rcases cases' with rfl | rfl
        · exact ⟨h.1.symm.trans k.1,h.2.1.symm.trans k.2.1⟩
        · exact ⟨h'.1.symm.trans k'.1,h'.2.1.symm.trans k'.2.1⟩
      have eo : o = o' := Prod.ext (both true).1 (both false).1
      have ea : a = a' := Prod.ext (both true).2 (both false).2
      subst o' a'
      exact Or.inr ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩

/-- Replace the time function inside the new limits. The order and both
clocks agree with the source on the whole line. -/
theorem common_motion (marks : A.M ⊆ N.M) (hk : K ∈ N.U)
    (p : fromPort A N K s i C) (q : fromPort A N K s j C) (diff : i ≠ j)
    (prior : ∀ w ∈ holds N K s, past A C w) :
    ∃ n : Motion, n.valid ∧ n.region = (slice N K s).region ∧
      n.readPort = (A.m C).readPort ∧ n.time = (A.m C).time ∧
      ∀ w ∈ holds N K s, ∀ x, AtBase N.M w.tip.rod x → n.fits w x := by
  obtain ⟨_,hw,_⟩ := p.2.2
  have base := (part_valid (N.valid K hk) (hw.2.1.trans hw.2.2).le).1
  change (slice N K s).valid at base
  have old := A.valid C p.2.1
  rcases matching_axes hk p.1 q.1 diff (shared_arm_axes marks hk p) (shared_arm_axes marks hk q)
    with ⟨v,l,r,b,t,l',r',b',t',e,e'⟩ | ⟨o,a,l,r,f,l',r',g,e,e'⟩
  · exact ⟨_,base,rfl,by rw [e,e']; rfl,by rw [e,e']; rfl,fun _ h _ bx => sliced_fit hk h bx⟩
  · rw [e] at old
    rw [e'] at base
    refine ⟨.bent o a l' r' f,⟨base.1,base.2.1,base.2.2.1,old.2.2.2⟩,
      by rw [e']; rfl,by rw [e]; rfl,by rw [e]; rfl,?_⟩
    intro w hw x bx
    have current := sliced_fit hk hw bx
    have orig := previous_fit marks p.2.1 hw.1 bx (prior w hw)
    rw [e] at orig
    rw [e'] at current
    obtain ⟨b,d,m,y,up,img,_⟩ := current
    exact ⟨b,d,m,y,up,img,orig.2.2.2.2.2.2⟩

theorem past_distinct (hc : C ∈ A.U) (prior : ∀ w ∈ holds N K s, past A C w) :
    Set.InjOn (A.m C).time (holds N K s) := by
  have congrTime {w u : Stroke} (eq : u.tip = w.tip) :
      (A.m C).time u = (A.m C).time w := by
    cases A.m C <;> simp only [Motion.time,sideOf,baseCoord,eq]
  intro w hw v hv e
  obtain ⟨a,ha,aw⟩ := prior w hw
  obtain ⟨b,hb,bv⟩ := prior v hv
  have eq := (A.timed.schedule C hc).distinct ha hb ((congrTime aw).trans (e.trans (congrTime bv).symm))
  exact (drawn_info N.plan.done.1).2.2 hw.1.1 hv.1.1 (aw.symm.trans ((congrArg Stroke.tip eq).trans bv))

end Lax610153Proofs
