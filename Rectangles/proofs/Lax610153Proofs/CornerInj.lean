import Lax610153.Groups
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups

private theorem edge_injective {I : Interval ℝ} (h : I.lo < I.hi) :
    Function.Injective (edge I) := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (h.ne eq.symm).elim
  · exact (h.ne eq).elim
  · rfl

theorem corner_injective {R : Cell} (size : proper R) : Function.Injective (corner R) := by
  intro a b eq
  exact Prod.ext (edge_injective size.1 (congrArg Prod.fst eq))
    (edge_injective size.2 (congrArg Prod.snd eq))

theorem at_stop_injective (w : Stroke) : Function.Injective (atStop w) := by
  intro a b eq
  cases hv : w.tip.rod.bar.vertical
  · simpa [atStop, hv] using congrArg Prod.snd eq
  · simpa [atStop, hv] using congrArg Prod.fst eq

/-- Exactly two strokes come from the two ends of each marked spine. -/
theorem spine_stroke_count {B : Cell} {D M : Set Rod} {E : Set Stroke}
    (h : Diagram B D) (m : SpinesOf D M) (done : Complete B D E) :
    {w ∈ E | w.tip.rod ∈ M}.ncard = 2 * M.ncard := by
  let code (w : Stroke) : Rod × Bool := (w.tip.rod, w.tip.high)
  have inj : Set.InjOn code {w ∈ E | w.tip.rod ∈ M} := by
    intro v hv w hw eq
    exact (drawn_info done.1).2.2 hv.1 hw.1 (congrArg (fun p => Tip.mk p.1 p.2) eq)
  have finiteM := h.finite.subset m.sub
  have image : code '' {w ∈ E | w.tip.rod ∈ M} =
      ((finiteM.toFinset ×ˢ Finset.univ : Finset (Rod × Bool)) : Set (Rod × Bool)) := by
    rw [Finset.coe_product, finiteM.coe_toFinset, Finset.coe_univ]
    ext ⟨i, a⟩
    constructor
    · rintro ⟨w, hw, eq⟩
      rw [← eq]
      exact ⟨hw.2, Set.mem_univ _⟩
    · rintro ⟨hi, -⟩
      have matchTip : Tip.mk i a ∈ Stroke.tip '' E := by
        rw [done.2]
        exact m.sub hi
      obtain ⟨w, hw, eq⟩ := matchTip
      exact ⟨w, ⟨hw, (congrArg Tip.rod eq).symm ▸ hi⟩,
        Prod.ext (congrArg Tip.rod eq) (congrArg Tip.high eq)⟩
  rw [← inj.ncard_image, image, Set.ncard_coe_finset, Finset.card_product,
    ← Set.ncard_eq_toFinset_card M finiteM, Finset.card_univ, Fintype.card_bool, Nat.mul_comm]

end Lax610153Proofs
