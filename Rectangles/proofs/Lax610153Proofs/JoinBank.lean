import Lax610153.Banks
import Lax610153Proofs.Classification
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Panels
open Lax610153.Orders Lax610153.Banks

private theorem corner_in_box {R : Cell} (r : proper R) (d : Dir) :
    corner R d ∈ boxSet R := by
  cases h : d.1 <;> cases k : d.2 <;>
    simp [corner, boxSet, edge, h, k, r.1.le, r.2.le]

private theorem positive_inward {R : Cell} {i : Rod} {d : Dir}
    (r : proper R) (h : positive i R)
    (val : coord (corner R d) i.bar.vertical = i.bar.level) :
    sign d i.bar.vertical = true := by
  have lower := h (corner R (true, true)) (corner_in_box r _)
  cases hv : i.bar.vertical
  · cases hd : d.2
    · have len := r.2
      simp [sign, coord, corner, edge, hv, hd] at val lower ⊢
      linarith
    · simp [sign, hd]
  · cases hd : d.1
    · have len := r.1
      simp [sign, coord, corner, edge, hv, hd] at val lower ⊢
      linarith
    · simp [sign, hd]

private theorem negative_inward {R : Cell} {i : Rod} {d : Dir}
    (r : proper R) (h : negative i R)
    (val : coord (corner R d) i.bar.vertical = i.bar.level) :
    sign d i.bar.vertical = false := by
  have upper := h (corner R (false, false)) (corner_in_box r _)
  cases hv : i.bar.vertical
  · cases hd : d.2
    · simp [sign, hd]
    · have len := r.2
      simp [sign, coord, corner, edge, hv, hd] at val upper ⊢
      linarith
  · cases hd : d.1
    · simp [sign, hd]
    · have len := r.1
      simp [sign, coord, corner, edge, hv, hd] at val upper ⊢
      linarith

/-- A pairing across a mixed corner preserves the occupied side of a marked
spine, provided both tiles are contained in one of its closed half-planes. -/
theorem join_bank {B R Q : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {i : Rod} (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F)
    (hi : i ∈ M) (sr : splitSide i R) (sq : splitSide i Q) (a : Join L R Q)
    (goodR : R ∈ good B M E L F) :
    positive i R ↔ positive i Q := by
  obtain ⟨_, d, e, mixed, _, same⟩ := a
  have tr := (c.tiles R).mp hr
  have tq := (c.tiles Q).mp hq
  have inR := corner_in_box tr.size d
  have inQ := corner_in_box tq.size e
  have forbidden (dirs : sign d i.bar.vertical ≠ sign e i.bar.vertical)
      (lev : coord (corner R d) i.bar.vertical = i.bar.level) : False := by
    obtain ⟨w, hw, hit⟩ := (corner_mixed_iff c hr d).mp mixed
    have stop : stopAt w = corner R d := hit
    have ds := tile_sector tr d
    have es := tile_sector tq e
    rw [← stop] at ds
    rw [← same, ← stop] at es
    obtain ⟨x, dx⟩ := (stop_sector_iff c.diagram c.done hw d).mp ds
    obtain ⟨y, ey⟩ := (stop_sector_iff c.diagram c.done hw e).mp es
    have parallel : w.tip.rod.bar.vertical = i.bar.vertical := by
      rw [← dx, ← ey] at dirs
      cases hwv : w.tip.rod.bar.vertical <;> cases hiv : i.bar.vertical
      · rfl
      · simp [atStop, sign, hwv, hiv] at dirs
      · simp [atStop, sign, hwv, hiv] at dirs
      · rfl
    have level : coord (stopAt w) i.bar.vertical = i.bar.level := stop ▸ lev
    have onLine : along i.bar (axis i.bar (stopAt w)) = stopAt w := by
      cases hv : i.bar.vertical <;> simp [along, axis, coord, hv] at level ⊢
      all_goals rw [← level]
    have hwrod : w.tip.rod ∈ D := (drawn_info c.done.1).2.1 (Set.mem_image_of_mem Stroke.tip hw)
    have wr : w.tip.rod = i := by
      by_contra diff
      exact no_parallel (c.diagram.generic _ hwrod _ (c.spines.sub hi) diff)
        parallel (position w.tip w.len) (axis i.bar (stopAt w)) onLine.symm
    exact goodR.2 (Or.inr (Or.inr ⟨d, w, hw, wr.symm ▸ hi, stop⟩))
  constructor
  · intro rp
    by_contra qnp
    have qn := sq.resolve_left qnp
    have levR : coord (corner R d) i.bar.vertical = i.bar.level :=
      le_antisymm (same.symm ▸ qn _ inQ) (rp _ inR)
    have levQ : coord (corner Q e) i.bar.vertical = i.bar.level := same ▸ levR
    have rd := positive_inward tr.size rp levR
    have qe := negative_inward tq.size qn levQ
    exact forbidden (by simp [rd, qe]) levR
  · intro qp
    by_contra rnp
    have rn := sr.resolve_left rnp
    have levR : coord (corner R d) i.bar.vertical = i.bar.level :=
      le_antisymm (rn _ inR) (same.symm ▸ qp _ inQ)
    have levQ : coord (corner Q e) i.bar.vertical = i.bar.level := same ▸ levR
    have rd := negative_inward tr.size rn levR
    have qe := positive_inward tq.size qp levQ
    exact forbidden (by simp [rd, qe]) levR

end Lax610153Proofs
