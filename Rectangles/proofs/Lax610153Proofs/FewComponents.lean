import Lax610153.Tiling
import Mathlib.Data.Set.Card

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines
open Lax610153.Regions Lax610153.Definitions Lax610153.Ranking

/-- A preconnected part accounts for at most one component. Each point in the
    finite remainder accounts for at most one further component. -/
theorem few_components {Z C F : Region} (sub : C ⊆ Z) (conn : IsPreconnected C)
    (hf : F.Finite) (cover : Z ⊆ C ∪ F) : AtMostComponents Z (F.ncard + 1) := by
  classical
  let rest := hf.toFinset.image (connectedComponentIn Z)
  have restCard : rest.card ≤ F.ncard := by
    rw [Set.ncard_eq_toFinset_card F hf]
    exact Finset.card_image_le
  have memRest {p : Point} (hp : p ∈ F) : connectedComponentIn Z p ∈ rest :=
    Finset.mem_image.mpr ⟨p, hf.mem_toFinset.mpr hp, rfl⟩
  by_cases hC : C.Nonempty
  · obtain ⟨c, hc⟩ := hC
    refine ⟨insert (connectedComponentIn Z c) rest, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right restCard 1)
    · intro p hp
      rcases cover hp with hpC | hpF
      · have same := connectedComponentIn_eq (conn.subset_connectedComponentIn hc sub hpC)
        rw [← same]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (memRest hpF)
  · refine ⟨rest, restCard.trans (Nat.le_succ _), ?_⟩
    intro p hp
    rcases cover hp with hpC | hpF
    · exact (hC ⟨p, hpC⟩).elim
    · exact memRest hpF

end Lax610153Proofs
