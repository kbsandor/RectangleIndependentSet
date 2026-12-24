import Lax610153.Children
import Lax610153Proofs.Protected
import Lax610153Proofs.TwoBoxes
import Lax610153Proofs.MotionSupport
import Lax610153Proofs.ArmCoordinates
import Lax610153Proofs.PastCoverage

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Groups Lax610153.Arms
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Panels Lax610153.PanelLemma
open Lax610153.Slices Lax610153.Subdivision Lax610153.Children Lax610153.Shapes

variable {B : Cell} {A : Source B} {N : Layout B} {K C Q : Set Cell} {s : Slot} {i j : Rod}

private def flatBox (R : Cell) (v : Bool) : Motion :=
  .flat v (normalAxis R v).lo (normalAxis R v).hi
    (normalAxis R (!v)).lo (normalAxis R (!v)).hi

private theorem box_axis_proper {R : Cell} (r : proper R) (v : Bool) :
    (normalAxis R v).lo < (normalAxis R v).hi := by
  cases v
  · exact r.2
  · exact r.1

private theorem box_slab (R : Cell) (v : Bool) :
    slab v (normalAxis R v).lo (normalAxis R v).hi
      (normalAxis R (!v)).lo (normalAxis R (!v)).hi = boxSet R := by
  ext p
  cases v
  · exact and_comm
  · rfl

private theorem flat_valid {R : Cell} (r : proper R) (v : Bool) : (flatBox R v).valid :=
  ⟨box_axis_proper r v, (box_axis_proper r (!v)).le⟩

private theorem flat_region {R : Cell} (r : proper R) (v : Bool) :
    (flatBox R v).region = boxSet R := by
  rw [flatBox, Motion.region, if_pos (box_axis_proper r (!v)), box_slab]

private theorem flat_fits {R : Cell} (r : proper R) {v : Bool} {w : Stroke} {x : ℝ}
    (orientation : sideOf w = !v) (held : arm w.tip x ⊆ interior (boxSet R)) :
    (flatBox R v).fits w x :=
  ⟨orientation, box_axis_proper r (!v), (box_slab R v).symm ▸ held⟩

private def sourceChild (N : Layout B) (K : Set Cell) (s : Slot) (i : Rod) (R : Cell) : Child :=
  ⟨flatBox R i.bar.vertical, {w ∈ holds N K s | i.label = w.tip.rod.label}⟩

private def idleChild (R : Cell) : Child := ⟨flatBox R true, ∅⟩

private theorem source_port (hk : K ∈ N.U) (hi : i ∈ N.P K) {R : Cell} {k : Rod}
    (h : active N K (sourceChild N K s i R) k) : k = i := by
  obtain ⟨kp, w, hw, label⟩ := h
  have im := (N.til.portData K hk i hi).1
  have km := (N.til.portData K hk k kp).1
  exact N.plan.spines.labels km im (label.trans hw.2.symm)

private theorem idle_ready {R : Cell} (r : proper R)
    (sub : boxSet R ⊆ (slice N K s).region) : Ready A N K s (idleChild R) := by
  refine ⟨flat_valid r true, ?_, Set.empty_subset _, ?_, ?_, ?_⟩
  · simpa only [idleChild, flat_region r true] using sub
  · intro w hw _ _
    exact hw.elim
  · intro w hw _ _ _
    exact hw.elim
  · intro k H l D feed _
    obtain ⟨_, _, w, hw, _, _⟩ := feed
    exact hw.elim

private theorem source_ready {R : Cell} (hk : K ∈ N.U) (hi : i ∈ N.P K)
    (r : proper R) (sub : boxSet R ⊆ (slice N K s).region)
    (held : ∀ w ∈ holds N K s, i.label = w.tip.rod.label →
      ∀ x, AtBase N.M w.tip.rod x → arm w.tip x ⊆ interior (boxSet R))
    (pi : ∀ k H D, fromPort A N K s k H → fromPort A N K s k D → H = D) :
    Ready A N K s (sourceChild N K s i R) := by
  refine ⟨flat_valid r _, ?_, fun _ hw => hw.1, ?_, ?_, ?_⟩
  · simpa only [sourceChild, flat_region r i.bar.vertical] using sub
  · intro w hw x bx
    have dir := (held_base hk hw.1.1 hi hw.2).1
    exact flat_fits r (by simpa only [Bool.not_not] using congrArg Bool.not dir)
      (held w hw.1 hw.2 x bx)
  · intro w hw u hu eq
    have schedule := N.timed.schedule K hk
    apply schedule.distinct hw.1.1 hu.1.1
    rw [← schedule.reads w hw.1.1 i hi hw.2, ← schedule.reads u hu.1.1 i hi hu.2]
    exact congrArg ((N.m K).readPort i) eq
  · have locate (k : Rod) (H : Set Cell) (f : feeds A N K (sourceChild N K s i R) k H) :
        k = i ∧ fromPort A N K s k H := by
      obtain ⟨kp, hH, w, hw, label, before⟩ := f
      exact ⟨source_port hk hi ⟨kp, w, hw, label⟩, ⟨kp, hH, w, hw.1, label, before⟩⟩
    intro k H l D feed feed'
    obtain ⟨ki, fromH⟩ := locate k H feed
    obtain ⟨li, fromD⟩ := locate l D feed'
    exact ⟨pi i H D (ki ▸ fromH) (li ▸ fromD), fun diff => (diff (ki.trans li.symm)).elim⟩

/-- Two different old sources give one protected child each and at most
32 idle rectangles covering the remaining part of the slice. -/
theorem two_sources (marks : A.M ⊆ N.M) (hk : K ∈ N.U)
    (p : fromPort A N K s i C) (q : fromPort A N K s j Q) (diff : i ≠ j) (ne : C ≠ Q)
    (allArms : ∀ w ∈ holds N K s,
      (i.label = w.tip.rod.label ∧ past A C w) ∨ (j.label = w.tip.rod.label ∧ past A Q w))
    (pi : ∀ k H D, fromPort A N K s k H → fromPort A N K s k D → H = D) :
    ∃ J, Division A N K s J := by
  classical
  obtain ⟨R, rSize, rOld, rNew, rArms⟩ := protected_box marks hk p
  obtain ⟨S, sSize, sOld, sNew, sArms⟩ := protected_box marks hk q
  have differentLabels : i.label ≠ j.label := fun label => diff
    (N.plan.spines.labels (N.til.portData K hk i p.1).1 (N.til.portData K hk j q.1).1 label)
  have sliceValid : (slice N K s).valid := by
    obtain ⟨w, hw, _, _⟩ := p.2.2
    exact (part_valid (N.valid K hk) (hw.2.1.trans hw.2.2).le).1
  obtain ⟨F, fFinite, fCount, fGood, fApart, fArea⟩ := motion_boxes sliceValid
  obtain ⟨G, gFinite, gCount, gGood, gApart, gCover⟩ :=
    two_boxes fFinite fCount fGood fApart rSize sSize
  rw [fArea] at gGood gCover
  let P := sourceChild N K s i R
  let T := sourceChild N K s j S
  let J : Set Child := insert P (insert T (idleChild '' G))
  have rRegion : P.m.region = boxSet R := flat_region rSize _
  have sRegion : T.m.region = boxSet S := flat_region sSize _
  have idleRegion (W : Cell) (hW : W ∈ G) : (idleChild W).m.region = boxSet W :=
    flat_region (gGood W hW).1 true
  have rReady : Ready A N K s P := by
    apply source_ready hk p.1 rSize rNew _ pi
    intro w hw label x bx
    have old : past A C w := by
      rcases allArms w hw with h | h
      · exact h.2
      · exact (differentLabels (label.trans h.1.symm)).elim
    exact rArms w hw label old x bx
  have sReady : Ready A N K s T := by
    apply source_ready hk q.1 sSize sNew _ pi
    intro w hw label x bx
    have old : past A Q w := by
      rcases allArms w hw with h | h
      · exact (differentLabels (h.1.trans label.symm)).elim
      · exact h.2
    exact sArms w hw label old x bx
  have classify {v : Child} (hv : v ∈ J) : v = P ∨ v = T ∨ ∃ W ∈ G, idleChild W = v := by
    simpa only [J, Set.mem_insert_iff, Set.mem_image] using hv
  have ready (v : Child) (hv : v ∈ J) : Ready A N K s v := by
    rcases classify hv with rfl | rfl | ⟨W, hW, rfl⟩
    · exact rReady
    · exact sReady
    · exact idle_ready (gGood W hW).1 (gGood W hW).2.1
  have remainderMem {W : Cell} (hW : W ∈ G) : idleChild W ∈ J :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hW))
  have pMem : P ∈ J := Set.mem_insert _ _
  have tMem : T ∈ J := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have regApart : Disjoint (interior (boxSet R)) (interior (boxSet S)) :=
    (A.apart p.2.1 q.2.1 ne).mono (interior_mono rOld) (interior_mono sOld)
  refine ⟨J, ⟨((gFinite.image idleChild).insert T).insert P, ?_, ready, ?_, ?_, ?_, ?_⟩⟩
  · have first : J.ncard ≤ (insert T (idleChild '' G)).ncard + 1 := Set.ncard_insert_le _ _
    have second := Set.ncard_insert_le T (idleChild '' G)
    have last := Set.ncard_image_le (f := idleChild) gFinite
    omega
  · ext z
    constructor
    · intro hz
      obtain ⟨v, hv, zV⟩ := Set.mem_iUnion₂.mp hz
      exact (ready v hv).sub zV
    · intro hz
      rcases gCover z hz with inR | inS | rem
      · exact Set.mem_iUnion₂.mpr ⟨P, pMem, rRegion.symm ▸ inR⟩
      · exact Set.mem_iUnion₂.mpr ⟨T, tMem, sRegion.symm ▸ inS⟩
      · obtain ⟨W, hW, inW⟩ := Set.mem_iUnion₂.mp rem
        exact Set.mem_iUnion₂.mpr ⟨idleChild W, remainderMem hW, (idleRegion W hW).symm ▸ inW⟩
  · intro v hv u hu distinct
    change Disjoint (interior v.m.region) (interior u.m.region)
    rcases classify hv with rfl | rfl | ⟨V, hV, rfl⟩ <;>
      rcases classify hu with rfl | rfl | ⟨W, hW, rfl⟩
    · exact (distinct rfl).elim
    · simpa only [rRegion, sRegion] using regApart
    · simpa only [rRegion, idleRegion W hW] using ((gGood W hW).2.2.1).symm
    · simpa only [rRegion, sRegion] using regApart.symm
    · exact (distinct rfl).elim
    · simpa only [sRegion, idleRegion W hW] using ((gGood W hW).2.2.2).symm
    · simpa only [rRegion, idleRegion V hV] using (gGood V hV).2.2.1
    · simpa only [sRegion, idleRegion V hV] using (gGood V hV).2.2.2
    · have neBoxes : V ≠ W := fun eq => distinct (congrArg idleChild eq)
      simpa only [idleRegion V hV, idleRegion W hW] using gApart hV hW neBoxes
  · intro w hw
    rcases allArms w hw with h | h
    · exact ⟨P, pMem, hw, h.1⟩
    · exact ⟨T, tMem, hw, h.1⟩
  · have activeCase (v : Child) (hv : v ∈ J) (k : Rod) (act : active N K v k) :
        (v = P ∧ k = i) ∨ (v = T ∧ k = j) := by
      rcases classify hv with rfl | rfl | ⟨W, _, rfl⟩
      · exact Or.inl ⟨rfl, source_port hk p.1 act⟩
      · exact Or.inr ⟨rfl, source_port hk q.1 act⟩
      · obtain ⟨_, w, hw, _⟩ := act
        exact hw.elim
    intro v hv u hu k av au
    have first := activeCase v hv k av
    have second := activeCase u hu k au
    grind

end Lax610153Proofs
