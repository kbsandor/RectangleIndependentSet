import Lax610153Proofs.WindowEvent
import Lax610153Proofs.WindowOffset

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.AxisWindows

/-- Each window is determined by a shell, the on-line or just-after
state at its event, and a strictly bounded window offset. -/
theorem count_windows {n : ℕ} (V : Family n) (key lo hi : Fin n → ℝ)
    (t : ℕ) (ht : 0 < t) : (windows V key lo hi t).card ≤ 2 * V.card * t := by
  classical
  let F := windows V key lo hi t
  have contains (W : (F : Set (Family n))) : window V key lo hi t W.val :=
    (Finset.mem_filter.mp W.property).2
  choose j member after straddling event using fun W => window_event ht (contains W)
  let code (W : (F : Set (Family n))) : Fin n × Bool × ℕ :=
    (j W, after W, earlier key W.val (j W))
  let slots := V ×ˢ ((Finset.univ : Finset Bool) ×ˢ Finset.range t)
  have atSlot : Set.MapsTo code (F.attach : Set (F : Set (Family n))) (slots : Set _) := by
    intro W _
    have bound : earlier key W.val (j W) < t := by
      rw [← (contains W).1]
      exact offset_lt (straddling W)
    exact Finset.mem_product.mpr ⟨member W, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr bound⟩⟩
  have unique : Function.Injective code := by
    intro W U same
    have sameShell : j W = j U := congrArg Prod.fst same
    have sameSide : after W = after U := congrArg (fun p => p.2.1) same
    have offsets : earlier key W.val (j W) = earlier key U.val (j W) := by
      simpa only [code, sameShell] using congrArg (fun p => p.2.2) same
    have uStraddle := straddling U
    have uEvent := event U
    rw [← sameShell] at uStraddle
    rw [← sameShell, ← sameSide] at uEvent
    apply Subtype.ext
    exact window_offset (event W) uEvent (straddling W) uStraddle
      ((contains W).1.trans (contains U).1.symm) offsets
  calc
    F.card = F.attach.card := Finset.card_attach.symm
    _ ≤ slots.card := Finset.card_le_card_of_injOn code atSlot unique.injOn
    _ = 2 * V.card * t := by
      simp only [slots, Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]
      ac_rfl

end Lax610153Proofs
