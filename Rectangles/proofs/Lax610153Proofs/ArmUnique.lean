import Lax610153.Fragments
import Lax610153Proofs.Classification
import Lax610153Proofs.RouteCross

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups
open Lax610153.Arms Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
open Lax610153.Fragments

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {w v : Stroke} {x y : ℝ} {p : Point}

private theorem stroke_rod_mem (c : Plan B D M E F L) (hw : w ∈ E) : w.tip.rod ∈ D :=
  (drawn_info c.done.1).2.1 (Set.mem_image_of_mem _ hw)

theorem arm_base_inside (c : Plan B D M E F L) (hw : w ∈ E)
    (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x) :
    x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi := by
  have hi : w.tip.rod ∈ D \ M := ⟨stroke_rod_mem c hw, iw⟩
  obtain ⟨y, hy, by'⟩ := tooth_base_coord c.diagram c.spines hi
  have eq := (base_unique c.diagram c.spines hi).unique by' bx
  exact (along_injective w.tip.rod.bar eq) ▸ hy

private theorem arm_on_rod {e : Tip} (base : AtBase M e.rod x) (h : p ∈ arm e x) :
    p ∈ points e.rod.bar := by
  obtain ⟨s, hs, rfl⟩ := h
  have bx : x ∈ Set.Icc e.rod.bar.lo e.rod.bar.hi := along_mem.mp base.1
  apply along_mem.mpr
  cases hh : e.high <;> simp [PathTo, tipCoord, hh] at hs
  · exact ⟨hs.1, hs.2.le.trans bx.2⟩
  · exact ⟨bx.1.trans hs.1.le, hs.2⟩

private theorem tooth_parallel (m : SpinesOf D M) {i j : Rod}
    (hi : i ∈ D \ M) (hj : j ∈ D \ M) (eq : i.label = j.label) :
    i.bar.vertical = j.bar.vertical := by
  obtain ⟨k, hk, lab, dir⟩ := m.tooth i hi.1
  obtain ⟨l, hl, lab', dir'⟩ := m.tooth j hj.1
  have kl : k = l := m.labels hk hl (lab.symm.trans (eq.trans lab'))
  subst l
  have perp := dir.resolve_left (fun e => hi.2 (e.symm ▸ hk))
  have perp' := dir'.resolve_left (fun e => hj.2 (e.symm ▸ hk))
  cases ki : k.bar.vertical <;> cases ii : i.bar.vertical <;> cases jj : j.bar.vertical <;> simp_all

private theorem arm_direction {e : Tip} {s : ℝ}
    (hs : s ∈ PathTo x (tipCoord e) e.high) : if e.high then x < s else s < x := by
  cases hv : e.high <;> simp [PathTo, tipCoord, hv] at hs ⊢
  · exact hs.2
  · exact hs.1

private theorem agree_direction {s x : ℝ} {a b : Bool}
    (ha : if a then x < s else s < x) (hb : if b then x < s else s < x) : a = b := by
  cases a <;> cases b <;> simp at ha hb ⊢ <;> exact (lt_asymm ha hb).elim

/-- A point in the original part of an arm belongs to only that arm. -/
theorem arm_unique (c : Plan B D M E F L) (hw : w ∈ E) (hv : v ∈ E)
    (iw : w.tip.rod ∉ M) (iv : v.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (by' : AtBase M v.tip.rod y)
    (a : p ∈ arm w.tip x) (b : p ∈ arm v.tip y) : w = v := by
  have wr := stroke_rod_mem c hw
  have vr := stroke_rod_mem c hv
  have pW := arm_on_rod bx a
  have pV := arm_on_rod by' b
  have sameLabel : w.tip.rod.label = v.tip.rod.label := by
    by_contra ne
    exact Set.disjoint_left.mp (c.diagram.apart _ wr _ vr ne) pW pV
  have rods := one_direction (E := E) c.diagram wr vr (Or.inl pW) (Or.inl pV)
    (tooth_parallel c.spines ⟨wr, iw⟩ ⟨vr, iv⟩ sameLabel)
  have xy : x = y := along_injective w.tip.rod.bar
    ((base_unique c.diagram c.spines ⟨wr, iw⟩).unique bx (rods.symm ▸ by'))
  obtain ⟨s, hs, sp⟩ := a
  obtain ⟨t, ht, tp⟩ := b
  rw [rods] at sp
  have st := along_injective v.tip.rod.bar (sp.trans tp.symm)
  have wh := arm_direction hs
  rw [st, xy] at wh
  have high := agree_direction wh (arm_direction ht)
  exact (drawn_info c.done.1).2.2 hw hv (congrArg₂ Tip.mk rods high)

end Lax610153Proofs
