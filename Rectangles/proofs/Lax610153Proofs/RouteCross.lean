import Lax610153.Arms
import Lax610153Proofs.Classification
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups
open Lax610153.Arms Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {w : Stroke} {x t : ℝ} {d : Dir}

private theorem perpendicular_base (m : SpinesOf D M) {i j : Rod} (hi : i ∈ D \ M)
    (hj : j ∈ M) (lab : i.label = j.label) : i.bar.vertical ≠ j.bar.vertical := by
  obtain ⟨k, hk, ik, dir⟩ := m.tooth i hi.1
  have kj : k = j := m.labels hk hj (ik.symm.trans lab)
  subst k
  exact dir.resolve_left fun eq => hi.2 (eq.symm ▸ hj)

theorem tooth_base_coord (h : Diagram B D) (m : SpinesOf D M) {i : Rod}
    (hi : i ∈ D \ M) : ∃ x ∈ Set.Ioo i.bar.lo i.bar.hi, AtBase M i x := by
  obtain ⟨p, hp⟩ := (base_unique h m hi).exists
  obtain ⟨x, _, hx⟩ := on_rod hp.1
  obtain ⟨j, hj, lab, jp⟩ := hp.2
  obtain ⟨y, _, hy⟩ := on_rod jp
  have perp := perpendicular_base m hi hj lab
  have coord : x = j.bar.level :=
    (along_cross (hx.trans hy.symm)).resolve_left (fun same => perp same.1.symm)
  exact ⟨x, coord.symm ▸ h.base i hi.1 j (m.sub hj) lab perp,
    show Base M i (along i.bar x) from hx.symm ▸ hp⟩

private theorem line_off_frame_corner (h : Diagram B D) {i : Rod} (hi : i ∈ D)
    (t : ℝ) (d : Dir) : along i.bar t ≠ corner B d := by
  have q := h.inside i hi (along_mem.mpr ⟨le_rfl, i.bar.length_pos.le⟩)
  intro eq
  cases hv : i.bar.vertical
  · have base : i.bar.level ∈ Set.Ioo B.y.lo B.y.hi := by
      simpa [along, hv] using q.2
    have level : i.bar.level = edge B.y d.2 := by
      simpa [along, corner, hv] using congrArg Prod.snd eq
    cases hd : d.2 <;> simp [edge, hd] at level <;> linarith [base.1, base.2]
  · have base : i.bar.level ∈ Set.Ioo B.x.lo B.x.hi := by
      simpa [along, hv] using q.1
    have level : i.bar.level = edge B.x d.1 := by
      simpa [along, corner, hv] using congrArg Prod.fst eq
    cases hd : d.1 <;> simp [edge, hd] at level <;> linarith [base.1, base.2]

private theorem original_on_line (h : Diagram B D) {i j : Rod} (hi : i ∈ D) (hj : j ∈ D)
    (dir : j.bar.vertical = i.bar.vertical) (hp : along i.bar t ∈ points j.bar) : j = i := by
  obtain ⟨s, _, hs⟩ := on_rod hp
  exact by_contra fun ne => no_parallel (h.generic j hj i hi ne) dir s t hs

private theorem route_off_base (ht : t ∈ route w x) : t ≠ x := by
  cases hv : w.tip.high <;> simp [route, PathTo, hv] at ht
  · exact ht.2.ne
  · exact ht.1.ne'

/-- A corner on the arm line from its base to its stop, omitting the base, is mixed. -/
theorem route_corner_mixed (c : Plan B D M E F L) (_hw : w ∈ E)
    (hi : w.tip.rod ∈ D \ M) (_hx : x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi)
    (bx : AtBase M w.tip.rod x) (ht : t ∈ route w x) (hr : R ∈ F)
    (eq : corner R d = along w.tip.rod.bar t) : MixedAt (L R) d := by
  rcases classify_corner c hr d with frame | ⟨v, hv, _, stop, _⟩ | ⟨j, hj, cross⟩
  · exact (line_off_frame_corner c.diagram hi.1 t d (eq.symm.trans frame)).elim
  · exact (corner_mixed_iff c hr d).mpr ⟨v, hv, stop⟩
  rw [eq] at cross
  obtain ⟨jp, k, hk, lab, kp⟩ := cross
  have perp := perpendicular_base c.spines hj hk lab
  by_cases dir : j.bar.vertical = w.tip.rod.bar.vertical
  · have ji := original_on_line c.diagram hi.1 hj.1 dir jp
    subst j
    have b : AtBase M w.tip.rod t := ⟨jp, k, hk, lab, kp⟩
    have e := (base_unique c.diagram c.spines hi).unique b bx
    exact ((route_off_base ht) (along_injective w.tip.rod.bar e)).elim
  have same : k.bar.vertical = w.tip.rod.bar.vertical := by
    cases jv : j.bar.vertical <;> cases kv : k.bar.vertical <;>
      cases wv : w.tip.rod.bar.vertical <;> simp_all
  have ki := original_on_line c.diagram hi.1 (c.spines.sub hk) same kp
  exact (hi.2 (ki ▸ hk)).elim

end Lax610153Proofs
