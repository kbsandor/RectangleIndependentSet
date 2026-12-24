import Lax610153.Atlas
import Lax610153Proofs.OffContact
import Lax610153Proofs.CornerCarriers
import Lax610153Proofs.FrameSectors
import Lax610153Proofs.BaseSectors
import Lax610153Proofs.SectorTile
import Lax610153Proofs.StopSectors
import Lax610153Proofs.CornerInj

/-!
# Classifying a tile corner by its two incident labels
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

theorem stop_labels_differ (h : Diagram B D) (hist : Drawn B D E)
    (hw : w ∈ E) {a b : Option ℕ}
    (u : Carrier B D E (stopAt w) false a) (v : Carrier B D E (stopAt w) true b) : a ≠ b := by
  have hi : w.tip.rod ∈ D := (drawn_info hist).2.1 (Set.mem_image_of_mem _ hw)
  have own : Carrier B D E (stopAt w) w.tip.rod.bar.vertical (some w.tip.rod.label) :=
    ⟨_,hi,rfl,rfl,stop_on_line hw⟩
  have miss {z : Bool} (ne : w.tip.rod.bar.vertical ≠ z)
      (c : Carrier B D E (stopAt w) z (some w.tip.rod.label)) : False := by
    obtain ⟨j,hj,dir,lab,hit⟩ := c
    have diff : w.tip.rod ≠ j := fun e => ne (e ▸ dir)
    obtain ⟨x,hx⟩ := extended_line hit
    exact ray_misses_sibling h hi hj lab.symm diff w.pos.le x hx.symm
  rintro rfl
  cases dir : w.tip.rod.bar.vertical
  · rw [dir] at own
    rw [carrier_unique h u own] at v
    exact miss (by simp [dir]) v
  · rw [dir] at own
    rw [carrier_unique h v own] at u
    exact miss (by simp [dir]) u

theorem pure_base (h : Diagram B D) (m : SpinesOf D M) (hist : Drawn B D E)
    {n : ℕ} (a : Carrier B D E p false (some n)) (b : Carrier B D E p true (some n)) :
    atCrossing M p D := by
  have nw : p ∉ endpoints E := by
    rintro ⟨w,hw,rfl⟩
    exact stop_labels_differ h hist hw a b rfl
  obtain ⟨i,hi,vi,li,ai⟩ := a
  obtain ⟨j,hj,vj,lj,bj⟩ := b
  have diff : i ≠ j := by intro eq; subst j; simp_all
  obtain ⟨pi,pj⟩ := off_stop_lines h hist hi hj diff nw ai bj
  have lab := li.trans lj.symm
  obtain ⟨k,hk,ik,ik'⟩ := m.tooth i hi
  obtain ⟨l,hl,jl,jl'⟩ := m.tooth j hj
  have kl := m.labels hk hl (ik.symm.trans (lab.trans jl))
  subst l
  by_cases e : i = k
  · subst i
    exact ⟨j,⟨hj,fun h' => diff (m.labels hk h' lab)⟩,pj,k,hk,lab.symm,pi⟩
  have jk : j = k := by
    by_contra ne
    have ha := ik'.resolve_left e
    have hb := jl'.resolve_left ne
    cases dir : k.bar.vertical <;> simp [vi,vj,dir] at ha hb
  subst j
  exact ⟨i,⟨hi,fun h' => e (m.labels h' hk lab)⟩,pi,k,hk,lab,pj⟩

theorem corner_mixed_iff (c : Plan B D M E F L) (hr : R ∈ F) (d : Dir) :
    MixedAt (L R) d ↔ corner R d ∈ endpoints E := by
  have t := (c.tiles R).mp hr
  obtain ⟨a,b⟩ := corner_carriers t (c.labels R t) d
  refine ⟨mixed_carriers_stop c.diagram c.done.1 a b,?_⟩
  rintro ⟨w,hw,hw'⟩
  rw [← hw'] at a b
  exact stop_labels_differ c.diagram c.done.1 hw a b

theorem classify_corner (c : Plan B D M E F L) (hr : R ∈ F) (d : Dir) :
    corner R d = corner B d ∨
    (∃ w ∈ E, ∃ a, stopAt w = corner R d ∧ atStop w a = d) ∨
      atCrossing M (corner R d) D := by
  have t := (c.tiles R).mp hr
  by_cases hit : MixedAt (L R) d
  · obtain ⟨w,hw,eq⟩ := (corner_mixed_iff c hr d).mp hit
    have sec := tile_sector t d
    rw [← eq] at sec
    obtain ⟨a,ea⟩ := (stop_sector_iff c.diagram c.done hw d).mp sec
    exact Or.inr (Or.inl ⟨w,hw,a,eq,ea⟩)
  have same := not_not.mp (show ¬horizontal (L R) d ≠ vertical (L R) d from hit)
  obtain ⟨a,b⟩ := corner_carriers t (c.labels R t) d
  rw [← same] at b
  cases eq : horizontal (L R) d <;> rw [eq] at a b
  · exact Or.inl (frame_at_corner t a b)
  · exact Or.inr (Or.inr (pure_base c.diagram c.spines c.done.1 a b))

end Lax610153Proofs
