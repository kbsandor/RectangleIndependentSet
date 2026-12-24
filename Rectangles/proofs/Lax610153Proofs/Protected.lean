import Lax610153.Subdivision
import Lax610153Proofs.MotionBoxes
import Lax610153Proofs.MotionParts
import Lax610153Proofs.PartEvents
import Lax610153Proofs.BoxSupport

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Sectors Lax610153.Groups Lax610153.Arms
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Panels Lax610153.PanelLemma
open Lax610153.Slices Lax610153.Subdivision

private def commonBox (R S : Cell) : Cell :=
  ⟨⟨max R.x.lo S.x.lo, min R.x.hi S.x.hi⟩, ⟨max R.y.lo S.y.lo, min R.y.hi S.y.hi⟩⟩

private theorem common_box_eq (R S : Cell) : boxSet (commonBox R S) = boxSet R ∩ boxSet S := by
  ext p
  simp only [commonBox, boxSet, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, max_le_iff, le_min_iff]
  tauto

private theorem proper_from_interior {R : Cell} {p : Point} (h : p ∈ interior (boxSet R)) :
    proper R := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at h
  exact ⟨h.1.1.trans h.1.2, h.2.1.trans h.2.2⟩

private theorem fitting_same_tip (m : Motion) {w u : Stroke} {x : ℝ} (h : w.tip = u.tip) :
    m.fits w x ↔ m.fits u x := by
  cases m <;> simp [Motion.fits, baseCoord, tipHeight, sideOf, h]

private theorem lift_base {M N : Set Rod} (marks : M ⊆ N) {i : Rod} {x : ℝ}
    (h : AtBase M i x) : AtBase N i x := by
  obtain ⟨hi, j, hj, label, point⟩ := h
  exact ⟨hi, j, marks hj, label, point⟩

private theorem continuing_fit {B : Cell} {A : Source B} {N : Layout B} {K C : Set Cell}
    {s : Slot} {i : Rod} (marks : A.M ⊆ N.M) (hk : K ∈ N.U) (hc : C ∈ A.U)
    (hi : i ∈ N.M) {w : Stroke} (hw : w ∈ holds N K s) (lab : i.label = w.tip.rod.label)
    (before : past A C w) {x : ℝ} (bx : AtBase N.M w.tip.rod x) :
    (A.m C).fits w x ∧ (slice N K s).fits w x ∧ sideOf w = !i.bar.vertical := by
  obtain ⟨⟨member, tooth, y, by', held⟩, event⟩ := hw
  have rodMem : w.tip.rod ∈ N.D \ N.M := ⟨in_plan N.plan member, tooth⟩
  have unique {t : ℝ} (base : AtBase N.M w.tip.rod t) : t = x :=
    along_injective w.tip.rod.bar ((base_unique N.plan.diagram N.plan.spines rodMem).unique base bx)
  have same : y = x := unique by'
  subst y
  have fit := N.fits K hk w member tooth x bx held
  have inside := arm_base_inside N.plan member tooth bx
  have newFit : (slice N K s).fits w x := part_fits (N.valid K hk) inside fit event
  obtain ⟨u, ⟨oldMember, oldTooth, z, bz, oldHeld⟩, tip⟩ := before
  have oldFit := A.fits C hc u oldMember oldTooth z bz oldHeld
  have bz' : AtBase N.M w.tip.rod z := by
    simpa only [tip] using lift_base marks bz
  have sameBase := unique bz'
  subst z
  exact ⟨(fitting_same_tip (A.m C) tip).mp oldFit, newFit,
    Bool.eq_not_of_ne (tooth_direction N.plan.spines rodMem hi lab.symm)⟩

/-- All continuing arms from the same port fit strictly inside one rectangle
contained in both the former panel and the new slice. -/
theorem protected_box {B : Cell} {A : Source B} {N : Layout B} {K C : Set Cell} {s : Slot} {i : Rod}
    (marks : A.M ⊆ N.M) (hk : K ∈ N.U) (p : fromPort A N K s i C) :
    ∃ R : Cell, proper R ∧ boxSet R ⊆ area C ∧ boxSet R ⊆ (slice N K s).region ∧
      ∀ w ∈ holds N K s, i.label = w.tip.rod.label → past A C w →
        ∀ x, AtBase N.M w.tip.rod x → arm w.tip x ⊆ interior (boxSet R) := by
  obtain ⟨hi, hc, w, hw, lab, before⟩ := p
  have marked := (N.til.portData K hk i hi).1
  obtain ⟨x, bx, _⟩ := hw.1.2.2
  obtain ⟨fOld, fNew, dir⟩ := continuing_fit marks hk hc marked hw lab before bx
  have active : s.1 < s.2 := hw.2.1.trans hw.2.2
  have valid : (slice N K s).valid := (part_valid (N.valid K hk) active.le).1
  obtain ⟨P, _, subP, oldCorridor⟩ :=
    motion_corridor (A.valid C hc) ⟨w, x, fOld, dir⟩
  obtain ⟨Q, _, subQ, newCorridor⟩ := motion_corridor valid ⟨w, x, fNew, dir⟩
  rw [A.region C hc] at subP
  have inside : interior (boxSet (commonBox P Q)) =
      interior (boxSet P) ∩ interior (boxSet Q) := by
    rw [common_box_eq, interior_inter]
  have armTip := tip_in_arm w.tip (arm_base_inside N.plan hw.1.1 hw.1.2.1 bx)
  have tipInside : ray w.tip 0 ∈ interior (boxSet (commonBox P Q)) := by
    rw [inside]
    exact ⟨oldCorridor w x fOld dir armTip, newCorridor w x fNew dir armTip⟩
  refine ⟨commonBox P Q, proper_from_interior tipInside, ?_, ?_, ?_⟩
  · rw [common_box_eq]
    exact (Set.inter_subset_left).trans subP
  · rw [common_box_eq]
    exact (Set.inter_subset_right).trans subQ
  · intro u hu lab' before' y by'
    obtain ⟨fitOld, fitNew, direction⟩ := continuing_fit marks hk hc marked hu lab' before' by'
    rw [inside]
    exact fun z hz => ⟨oldCorridor u y fitOld direction hz, newCorridor u y fitNew direction hz⟩

end Lax610153Proofs
