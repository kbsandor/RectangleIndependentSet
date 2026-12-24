import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Groups Lax610153.Atlas Lax610153.Panels
open Lax610153.Mixed Lax610153.Sectors Lax610153.Arms Lax610153.Rotate

/-- Enlarging a supporting region preserves support if the enlarged
interior still avoids the marked spines. -/
theorem support_up {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {C K : Set Cell} {w : Stroke} {x : ℝ}
    (c : Plan B D M E F L) (clear : Disjoint (interior (area K)) (drawing M))
    (sub : area C ⊆ area K) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (hc : supported w.tip x (area C)) :
    supported w.tip x (area K) := by
  obtain ⟨_, i, hi, label, pointOnSpine⟩ := bx
  obtain ⟨z, _, atSpine⟩ := on_rod pointOnSpine
  have rod := in_plan c hw
  have perp := tooth_direction c.spines ⟨rod, iw⟩ hi label
  have level : z = w.tip.rod.bar.level := (along_cross atSpine).resolve_left
    (fun line => perp line.1)
  have interiorSpine : z ∈ Set.Ioo i.bar.lo i.bar.hi :=
    level.symm ▸ c.diagram.base i (c.spines.sub hi) w.tip.rod rod label.symm perp.symm
  have orientation : i.bar.vertical = !w.tip.rod.bar.vertical := by
    cases va : w.tip.rod.bar.vertical <;> cases vi : i.bar.vertical <;> simp_all
  refine ⟨hc.1.trans (interior_mono sub), fun a => ?_⟩
  have branch : Branch (drawing M) (along w.tip.rod.bar x) (!w.tip.rod.bar.vertical) a := by
    rw [← atSpine, ← orientation]
    exact branch_from_bar interiorSpine (fun _ h => Set.mem_iUnion₂.mpr ⟨i, hi, h⟩) a
  obtain ⟨s, spos, alongSpine⟩ := branch
  obtain ⟨t, tpos, alongChild⟩ := hc.2 a
  refine ⟨min s t, lt_min spos tpos, fun u hu => ?_⟩
  have fromChild := (alongChild u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩).1
  have onSpine := alongSpine u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  exact ⟨closure_mono sub fromChild, fun h => Set.disjoint_left.mp clear h onSpine⟩

end Lax610153Proofs
