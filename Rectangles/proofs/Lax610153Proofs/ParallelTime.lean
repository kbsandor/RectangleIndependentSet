import Lax610153.Pieces
import Lax610153Proofs.ActualArms
import Lax610153Proofs.ClockLaws

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Transfer
open Lax610153.Shapes Lax610153.ChainShapes Lax610153.Sweeps Lax610153.Schedules Lax610153.Pieces

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {C : Set Cell}

theorem interior_slab (v : Bool) (l r b t : ℝ) :
    interior (slab v l r b t) =
      {p | coord p v ∈ Set.Ioo l r ∧ coord p (!v) ∈ Set.Ioo b t} := by
  cases v
  · have swap : slab false l r b t = Set.Icc b t ×ˢ Set.Icc l r := by
      ext p
      exact and_comm
    rw [swap, interior_prod_eq, interior_Icc, interior_Icc]
    ext p
    exact and_comm
  · change interior (Set.Icc l r ×ˢ Set.Icc b t) = Set.Ioo l r ×ˢ Set.Ioo b t
    rw [interior_prod_eq, interior_Icc, interior_Icc]

private theorem parallel_carried_dir {v : Bool} (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (no : ¬ HasAxis M (labelsOf (L R)) (!v)) {w : Stroke} (hw : w ∈ carried M E C) :
    sideOf w = !v := by
  obtain ⟨hw, iw, x, bx, held⟩ := hw
  obtain ⟨i, hi, _, dir, _, _⟩ := arm_port c ne hc hw iw bx held
  have ori : i.bar.vertical = v := by
    by_contra diff
    have other : i.bar.vertical = !v := by
      cases hv : i.bar.vertical <;> cases v <;> simp [hv] at diff ⊢
    exact no ⟨i.bar.level, _, port_label c ne hc hi hr, i, hi.1, rfl, other, rfl⟩
  simpa only [dir, Bool.not_not] using congrArg Bool.not ori

private theorem arm_level {v : Bool} {w : Stroke} {x : ℝ} {p : Point}
    (d : sideOf w = !v) (hp : p ∈ arm w.tip x) : coord p (!v) = w.tip.rod.bar.level := by
  obtain ⟨s, _, rfl⟩ := hp
  rw [← d]
  cases hv : w.tip.rod.bar.vertical <;> simp [along, coord, sideOf, hv]

/-- A straight panel is swept by increasing physical position along either port. -/
theorem parallel_schedule {v : Bool} {l r b t : ℝ} (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (no : ¬ HasAxis M (labelsOf (L R)) (!v)) (shape : Straight C L v l r b t) :
    Schedule M E C (ports C M) (fun w => w.tip.rod.bar.level) (fun _ => id)
      (crossCut v l r b t) := by
  classical
  refine ⟨fun _ _ => id_clock, ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩
  · intro w hw u hu eq
    exact carried_injective c ne hc hw hu
      ((parallel_carried_dir c ne hc hr no hw).trans (parallel_carried_dir c ne hc hr no hu).symm) eq
  · intro s p hp
    rw [shape.region, interior_slab]
    exact ⟨hp.1, hp.2.1.symm ▸ hp.2.2⟩
  · intro w hw iw x bx held s
    have dir := parallel_carried_dir c ne hc hr no
      (show w ∈ carried M E C from ⟨hw, iw, x, bx, held⟩)
    by_cases event : s = w.tip.rod.bar.level
    · rw [if_pos event]
      apply Set.inter_eq_left.mpr
      intro p hp
      have within := held.1 hp
      rw [shape.region, interior_slab] at within
      have coord_eq : coord p (!v) = s := (arm_level dir hp).trans event.symm
      exact ⟨within.1, coord_eq, coord_eq ▸ within.2⟩
    · rw [if_neg event]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, cut⟩
      exact event (cut.2.1.symm.trans (arm_level dir hp))

end Lax610153Proofs
