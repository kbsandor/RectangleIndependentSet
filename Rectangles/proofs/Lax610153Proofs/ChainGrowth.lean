import Lax610153Proofs.TilePattern
import Lax610153Proofs.GoodTile
import Lax610153Proofs.MeasureStep
import Lax610153Proofs.ChainLabels
import Lax610153Proofs.SectorCard
import Lax610153Proofs.SectorTiles

/-!
# Choosing the sector leading to a larger contact

At a contact of an arm choose the sector increasing the coordinate
normal to the arm. If there is a spine parallel to the arm, increase
the distance from that spine instead. Two mixed corners on the same
side would put this spine on the opposite side of the tile, which
contradicts this choice. In the perpendicular case a diagonal step
is also impossible. Thus the other distance is unchanged.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

private theorem along_member (l : Labels) (a : Dir) (v : Bool) :
    nameAt l a v ∈ pairAt l a := by
  cases v <;> simp [nameAt,pairAt]

private theorem step_normal {v : Bool} {u : ℝ}
    (m : SpinesOf D M) (r : proper R) {l : Labels} (rule : LocalRule M R l)
    (two : mixed l = 2) (hd : MixedAt l d) (he : MixedAt l e) (ne : d ≠ e)
    (out : spineAt M (nameAt l d v) (!v) u)
    (go : sign d v = direction M (pairAt l d) (corner R d) v) : sign d v ≠ sign e v := by
  intro same
  let a : Dir := if v then (!d.1,d.2) else (d.1,!d.2)
  have ax : axisOf M (pairAt l d) v (coord (corner R a) v) :=
    same_side_axis m r rule two hd he ne same
  have has : HasAxis M (pairAt l d) v := ⟨_,ax⟩
  have away' := direction_away (p := corner R d) has
  rw [← go,← axes_unique m out ax (center_spec has)] at away'
  have diff : sign d v ≠ sign a v := by cases v <;> simp [a,sign]
  have step := opposite_coord r diff
  cases s : sign d v <;> simp only [away,farther,s,Bool.false_eq_true,if_false,if_true] at away' step
  · exact step.not_ge away'
  · exact step.not_ge away'

theorem local_growth {v : Bool} {u : ℝ}
    (m : SpinesOf D M) (r : proper R) {l : Labels} (rule : LocalRule M R l)
    (two : mixed l = 2) (hd : MixedAt l d) (he : MixedAt l e) (ne : d ≠ e)
    (out : spineAt M (nameAt l d v) (!v) u)
    (go : sign d v = direction M (pairAt l d) (corner R d) v) :
    measureAt M (pairAt l d) (corner R d) < measureAt M (pairAt l d) (corner R e) := by
  have diff := step_normal m r rule two hd he ne out go
  have own : HasAxis M (pairAt l d) (!v) := ⟨u,_,along_member _ _ _,out⟩
  refine measure_step own (go ▸ opposite_coord r diff) ?_
  rintro ⟨y,hy⟩
  exact equal_coord R ((no_diagonal m rule two hd he out hy).resolve_left diff)

/-- In the chosen sector a good tile leads to a strictly larger
contact, using the same pair of labels. -/
theorem larger_contact (c : Plan B D M E F L) (ne : M.Nonempty)
    (hw : w ∈ E) (hr : R ∈ good B M E L F)
    (eq : corner R d = stopAt w)
    (go : sign d w.tip.rod.bar.vertical =
      direction M (labelsOf (L R)) (stopAt w) w.tip.rod.bar.vertical) :
    ∃ e, MixedAt (L R) e ∧
      measureAt M (labelsOf (L R)) (stopAt w) < measureAt M (labelsOf (L R)) (corner R e) := by
  have hd := (corner_mixed_iff c hr.1 d).mpr ⟨w,hw,eq.symm⟩
  have two := good_two c ne hr
  obtain ⟨a,⟨ha,da⟩,_⟩ := two_dirs _ two hd
  obtain ⟨u,out⟩ := good_outgoing c hr hw eq
  have r := ((c.tiles R).mp hr.1).size
  rw [pair_labels two hd,← eq] at go ⊢
  exact ⟨a,ha,local_growth c.spines r (good_rule c hr) two hd ha da out go⟩

end Lax610153Proofs
