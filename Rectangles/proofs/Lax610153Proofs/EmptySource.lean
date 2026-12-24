import Lax610153Proofs.UpdateTheorem
import Lax610153Proofs.SmallSection
import Lax610153Proofs.ParallelTime

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Groups Lax610153.Panels
open Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps Lax610153.Schedules
open Lax610153.Transfer Lax610153.Pieces Lax610153.Copies Lax610153.Slices

/-- Before any comb is drawn, the frame has one panel and is swept by height. -/
theorem empty_source {B : Cell} (size : proper B) :
    ∃ A : Source B, A.D = ∅ ∧ A.M = ∅ ∧ A.E = ∅ ∧ A.U = {{B}} ∧
      A.P = (fun _ => ∅) ∧
      A.m = (fun _ => Lax610153.Slices.Motion.flat true B.x.lo B.x.hi B.y.lo B.y.hi) := by
  have diagram : Diagram B ∅ := ⟨Set.finite_empty, by simp, by simp, by simp, by simp⟩
  have done : Complete B ∅ ∅ := ⟨Drawn.start, by simp [tips]⟩
  obtain ⟨F, L, plan⟩ := plan_exists size diagram spines_empty done
  let U : Set (Set Cell) := {{B}}
  let P : Set Cell → Set Rod := fun _ => ∅
  let m : Set Cell → Motion := fun _ => .flat true B.x.lo B.x.hi B.y.lo B.y.hi
  have areaFrame : area ({B} : Set Cell) = boxSet B := by
    ext p
    simp [area]
  have slabFrame : slab true B.x.lo B.x.hi B.y.lo B.y.hi = boxSet B := rfl
  have timed : Timed ∅ ∅ U P (fun C => (m C).time) (fun z => (m z.1).readPort z.2)
      (fun C => (m C).cutAt) := by
    constructor
    · intro C hc
      have eq : C = {B} := hc
      subst C
      refine ⟨fun _ hi => hi.elim, ?_, ?_, ?_, ?_⟩
      · intro w hw
        exact hw.1.elim
      · intro t p hp
        rw [areaFrame, ← slabFrame, interior_slab]
        exact ⟨hp.1, hp.2.1.symm ▸ hp.2.2⟩
      · intro w hw
        exact hw.elim
      · intro w hw
        exact hw.1.elim
    · intro C _ t
      exact cross_small true size.1 t
  let A : Source B :=
    { D := ∅
      M := ∅
      E := ∅
      F := F
      L := L
      U := U
      P := P
      m := m
      plan := plan
      finite := Set.finite_singleton _
      inside := by
        intro C hc
        have eq : C = {B} := hc
        rw [eq, areaFrame]
      cover := by
        intro p hp
        exact ⟨{B}, Set.mem_singleton _, areaFrame.symm ▸ hp⟩
      apart := by
        intro C hc Q hq ne
        exact (ne ((Set.mem_singleton_iff.mp hc).trans (Set.mem_singleton_iff.mp hq).symm)).elim
      clear := by
        intro C _
        simp [drawing]
      portCount := by
        intro C _
        simp [P]
      portData := by
        intro C _ i hi
        exact hi.elim
      separate := by
        intro z y hz
        exact hz.2.elim
      bases := by
        intro w hw
        exact hw.elim
      timed := timed
      valid := fun _ _ => ⟨size.1, size.2.le⟩
      region := by
        intro C hc
        have eq : C = {B} := hc
        rw [eq, areaFrame]
        simp only [m, Motion.region, if_pos size.2, slabFrame]
      fits := by
        intro C _ w hw
        exact hw.elim }
  exact ⟨A, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Lax610153Proofs
