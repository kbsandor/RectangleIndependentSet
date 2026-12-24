import Lax610153Proofs.Quadrant
import Lax610153Proofs.ParallelJoin

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {d : Dir}

private theorem stop_off_parallel_spine (c : Plan B D M E F L) {i : Rod} {w : Stroke}
    (hi : i ∈ M) (hw : w ∈ E) (notMarked : w.tip.rod ∉ M)
    (parallel : w.tip.rod.bar.vertical = i.bar.vertical) :
    coord (stopAt w) i.bar.vertical ≠ i.bar.level := by
  intro level
  have onLine : along i.bar (axis i.bar (stopAt w)) = stopAt w := by
    cases hv : i.bar.vertical <;> simp [along, axis, coord, hv] at level ⊢
    all_goals rw [← level]
  exact no_parallel (c.diagram.generic _ (in_plan c hw) _ (c.spines.sub hi)
    (fun eq => notMarked (eq.symm ▸ hi))) parallel _ _ onLine.symm

private theorem incoming_label (c : Plan B D M E F L) (hr : R ∈ F) {w : Stroke}
    (hw : w ∈ E) (hit : stopAt w = corner R d) : some w.tip.rod.label ∈ labelsOf (L R) := by
  have t := (c.tiles R).mp hr
  have fromStroke : Carrier B D E (stopAt w) w.tip.rod.bar.vertical (some w.tip.rod.label) :=
    ⟨w.tip.rod, in_plan c hw, rfl, rfl, stop_on_line hw⟩
  have both := corner_carriers t (c.labels R t) d
  rw [hit] at fromStroke
  refine ⟨d, ?_⟩
  cases hv : w.tip.rod.bar.vertical <;> rw [hv] at fromStroke
  · exact Or.inl (carrier_unique c.diagram fromStroke both.1)
  · exact Or.inr (carrier_unique c.diagram fromStroke both.2)

/-- In the perpendicular case, neither axis passes through a mixed corner. -/
theorem contact_off_axes (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F) (both : ∀ v, HasAxis M (labelsOf (L R)) v)
    (hd : MixedAt (L R) d) {v : Bool} {x : ℝ}
    (ax : axisOf M (labelsOf (L R)) v x) : coord (corner R d) v ≠ x := by
  obtain ⟨w, hw, hit⟩ := (corner_mixed_iff c hr.1 d).mp hd
  change stopAt w = corner R d at hit
  have tooth : w.tip.rod ∉ M :=
    fun mark => hr.2 (Or.inr (Or.inr ⟨d, w, hw, mark, hit⟩))
  by_cases parallel : w.tip.rod.bar.vertical = v
  · obtain ⟨_, _, i, hi, _, iv, level⟩ := ax
    have no := stop_off_parallel_spine c hi hw tooth (parallel.trans iv.symm)
    rwa [hit, iv, level] at no
  obtain ⟨j, hj, label, direction⟩ := c.spines.tooth w.tip.rod (in_plan c hw)
  have dir := direction.resolve_left fun eq => tooth (eq.symm ▸ hj)
  have perp : j.bar.vertical = !w.tip.rod.bar.vertical := by
    cases hw' : w.tip.rod.bar.vertical <;> cases hj' : j.bar.vertical <;> simp [hw', hj'] at dir ⊢
  have jv : j.bar.vertical = v := by
    rw [perp]
    cases hw' : w.tip.rod.bar.vertical <;> cases v <;> simp [hw'] at parallel ⊢
  have jlab : some j.label ∈ labelsOf (L R) := by
    rw [← label]
    exact incoming_label c hr.1 hw hit
  have jax : axisOf M (labelsOf (L R)) v j.bar.level := ⟨_, jlab, j, hj, rfl, jv, rfl⟩
  have equal := axis_unique_both c ne hr both ax jax
  have no := stop_off_own_spine c hj hw label perp
  rwa [hit, jv, ← equal] at no

end Lax610153Proofs
