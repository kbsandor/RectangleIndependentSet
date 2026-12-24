import Lax610153Proofs.FamilyTransfer
import Lax610153Proofs.RepackBound
import Lax610153Proofs.FrozenInsertion
namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Groups Lax610153.Versions
open Lax610153.CyclicStrip Lax610153.StripFamily
variable {B : Cell} {T : Source B} {m s : ℕ} {u : Record T m s}

theorem rejoin_ready {N : Layer s} {Z : Set (Cycle s)} {i j : ℕ}
    (current : Ready u N i) (old : Rings u Z)
    (apart : ∀ x, onRing N.rings x → ¬onRing Z x)
    (away : ∀ x y, N.path x y → ¬onRing Z x) (le : i + Z.ncard ≤ j) :
    Ready u ⟨N.path, N.rings ∪ Z⟩ j := by
  have comb : Rings u (N.rings ∪ Z) := by
    refine ⟨current.cycles.finite.union old.finite,
      fun C h => h.elim (current.cycles.regular _) (old.regular _),
      fun C h => h.elim (current.cycles.inside _) (old.inside _),
      fun C h => h.elim (current.cycles.sub _) (old.sub _),?_⟩
    rintro C (h | h) D (g | g) x a b
    · exact current.cycles.apart _ h _ g _ a b
    · exact (apart x ⟨C,h,a⟩ ⟨D,g,b⟩).elim
    · exact (apart x ⟨D,g,b⟩ ⟨C,h,a⟩).elim
    · exact old.apart _ h _ g _ a b
  refine ⟨comb,current.paired,current.sub,?_,
    domain_raise current.cost ((Nat.le_add_right _ _).trans le),
    (Set.ncard_union_le N.rings Z).trans ((Nat.add_le_add_right current.count _).trans le)⟩
  rintro x y xy ⟨C,h | h,e⟩
  · exact current.away x y xy ⟨C,h,e⟩
  · exact away x y xy ⟨C,h,e⟩

end Lax610153Proofs
