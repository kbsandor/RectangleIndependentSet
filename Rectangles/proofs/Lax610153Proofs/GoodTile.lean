import Lax610153.Atlas
import Lax610153Proofs.Classification
import Lax610153Proofs.SpineSide

/-!
# Local geometry of tiles retained for grouping
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}

theorem good_two (c : Plan B D M E F L) (ne : M.Nonempty) (hr : R ∈ good B M E L F) :
    mixed (L R) = 2 := by
  have t := (c.tiles R).mp hr.1
  exact le_antisymm (Nat.le_of_not_gt fun h => hr.2 (Or.inl h))
    (tile_mixed_lower c.diagram c.spines (ne.mono c.spines.sub) t (c.labels R t))

private theorem good_at_stop (c : Plan B D M E F L) (hr : R ∈ good B M E L F)
    {w : Stroke} (hw : w ∈ E) {d : Dir} (eq : corner R d = stopAt w) :
    (∃ u, spineAt M (nameAt (L R) d w.tip.rod.bar.vertical) (!w.tip.rod.bar.vertical) u) ∧
    ¬ onSpine M R (L R) d w.tip.rod.bar.vertical := by
  have t := (c.tiles R).mp hr.1
  have tooth : w.tip.rod ∉ M := fun spine => hr.2 (Or.inr (Or.inr ⟨d, w, hw, spine, eq.symm⟩))
  exact outgoing_tooth c.diagram c.spines c.done.1 hw tooth t (c.labels R t) eq

theorem good_rule (c : Plan B D M E F L) (hr : R ∈ good B M E L F) :
    LocalRule M R (L R) := by
  have t := (c.tiles R).mp hr.1
  intro d
  constructor
  · intro pure
    exact pure_spine c.diagram c.spines t (c.labels R t) pure
      (fun a eq => hr.2 (Or.inr (Or.inl ⟨d, a, eq⟩)))
  · intro mixed
    obtain ⟨w, hw, eq⟩ := (corner_mixed_iff c hr.1 d).mp mixed
    have off := (good_at_stop c hr hw eq.symm).2
    cases hv : w.tip.rod.bar.vertical <;> rw [hv] at off
    · exact fun both => off both.1
    · exact fun both => off both.2

theorem good_outgoing (c : Plan B D M E F L) (hr : R ∈ good B M E L F)
    {w : Stroke} (hw : w ∈ E) {d : Dir} (eq : corner R d = stopAt w) :
    ∃ u, spineAt M (nameAt (L R) d w.tip.rod.bar.vertical) (!w.tip.rod.bar.vertical) u :=
  (good_at_stop c hr hw eq).1

end Lax610153Proofs
