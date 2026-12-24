import Lax610153.Atlas
import Lax610153Proofs.SectorTile
import Lax610153Proofs.StopSectors
import Lax610153Proofs.FrameSectors
import Lax610153Proofs.CornerInj
import Lax610153Proofs.CornerCarriers

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

theorem plan_exists (size : proper B) (h : Diagram B D) (m : SpinesOf D M)
    (done : Complete B D E) : ∃ F L, Plan B D M E F L := by
  obtain ⟨F,L,all,lab⟩ := labelled_tiling size h done
  exact ⟨F,L,size,h,m,done,all,lab⟩

theorem tile_at_sector (c : Plan B D M E F L) (s : Sector (walls B D E) p d) :
    ∃! R, R ∈ F ∧ corner R d = p := by
  simp only [c.tiles]
  exact sector_tile (extended_tiling c.size c.diagram c.done) (walls_in_frame c.diagram c.done.1) s

theorem common_sector (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F)
    (eq : corner R d = corner Q d) : R = Q := by
  have sec := tile_sector ((c.tiles R).mp hr) d
  exact (tile_at_sector c sec).unique ⟨hr,rfl⟩ ⟨hq,eq.symm⟩

theorem frame_incident (c : Plan B D M E F L) (a : Dir) :
    ∃! R, R ∈ F ∧ ∃ d, corner R d = corner B a := by
  obtain ⟨R,⟨hr,eq⟩,un⟩ := tile_at_sector c (frame_sector c.size D E a)
  refine ⟨R,⟨hr,a,eq⟩,?_⟩
  rintro Q ⟨hq,d,ed⟩
  obtain ⟨x,y⟩ := frame_carriers B D E a
  rw [← ed] at x y
  have ha := frame_at_corner ((c.tiles Q).mp hq) x y
  have := corner_injective c.size (ha.symm.trans ed)
  subst d
  exact un Q ⟨hq,ed⟩

theorem incident_stop (c : Plan B D M E F L) (hw : w ∈ E) (a : Bool) :
    ∃! R, R ∈ F ∧ corner R (atStop w a) = stopAt w :=
  tile_at_sector c ((stop_sector_iff c.diagram c.done hw _).mpr ⟨a,rfl⟩)

theorem stop_pair (c : Plan B D M E F L) (hw : w ∈ E) :
    ∃ f : Bool → Cell, Function.Injective f ∧
      (∀ a, f a ∈ F ∧ corner (f a) (atStop w a) = stopAt w) ∧
      ∀ R ∈ F, ∀ d, corner R d = stopAt w → ∃ a, f a = R ∧ atStop w a = d := by
  choose f ff using fun a => (incident_stop c hw a).exists
  refine ⟨f,?_,ff,?_⟩
  · intro a b eq
    apply at_stop_injective w
    apply corner_injective ((c.tiles (f a)).mp (ff a).1).size
    rw [(ff a).2,eq,(ff b).2]
  intro R hr d eq
  have sec := tile_sector ((c.tiles R).mp hr) d
  rw [eq] at sec
  obtain ⟨a,rfl⟩ := (stop_sector_iff c.diagram c.done hw d).mp sec
  exact ⟨a,(incident_stop c hw a).unique (ff a) ⟨hr,eq⟩,rfl⟩

end Lax610153Proofs
