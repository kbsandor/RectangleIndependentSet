import Lax610153.Deletions
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability Lax610153.Deletions

theorem excludes_winner {α : Type} [LinearOrder α] {m s : ℕ} {F E : Lax610153.Walks.System}
    (U : Systems m) (winner : Tick → Fin m) (D : Tests m s α)
    (c : Lax610153.Deletions.Choice m s α)
    (dis : ∀ a b d, F a b → (E b d ∨ E d b) → False) :
    excludes E winner (inserted F E U winner D c) := by
  rintro v a b (⟨x, _, fromX, _, _⟩ | ⟨_, forward⟩ | ⟨_, backward⟩) fresh
  · exact (dis x a b fromX fresh).elim
  · exact ⟨forward.1, forward.2.1⟩
  · exact ⟨backward.2.1, backward.1⟩

end Lax610153Proofs
