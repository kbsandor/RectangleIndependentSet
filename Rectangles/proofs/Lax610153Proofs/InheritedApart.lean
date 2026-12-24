import Lax610153.Intervals
import Lax610153Proofs.GeometricTransfer

namespace Lax610153Proofs
open Lax610153.Predecessor Lax610153.Groups Lax610153.Transfer Lax610153.TimeRanges
open Lax610153.Subdivision Lax610153.Refinement Lax610153.Intervals

variable {B : Cell} {A : Source B} {N : Layout B}
variable {G : Lax610153.Children.Family A N} {J : Entry × Entry → Set ℝ}
variable {D : Set Arc} {R' : Ranges} {P : Lax610153.Walks.System}

/-- On a given spine, intersecting inherited intervals come from the
same old arc and the same two transfer links. -/
theorem inherited_apart (table : Presentation A R' P D)
    (apart : ∀ z ∈ links G, ∀ y ∈ links G, z.1.2 = y.1.2 →
      (physical z.1).2 = (physical y.1).2 → z ≠ y → Disjoint (J z) (J y)) :
    ∀ e ∈ inherited G J D, ∀ f ∈ inherited G J D, e.pos.2 = f.pos.2 → e ≠ f →
      Disjoint e.span f.span := by
  intro e he f hf axis ne
  obtain ⟨⟨⟨a, z⟩, z'⟩, ⟨ha, hz, hz', aPos, aNeg, _⟩, rfl⟩ := he
  obtain ⟨⟨⟨b, y⟩, y'⟩, ⟨hb, hy, hy', bPos, bNeg, _⟩, rfl⟩ := hf
  change z.2.2 = y.2.2 at axis
  have oldAxis : a.pos.2 = b.pos.2 := by
    rw [aPos, bPos, hz.2.1, hy.2.1, axis]
  apply Set.disjoint_left.mpr
  intro t ht hu
  change t ∈ (a.span ∩ J z) ∩ J z' at ht
  change t ∈ (b.span ∩ J y) ∩ J y' at hu
  have eq : a = b := by
    by_contra diff
    exact Set.disjoint_left.mp (table.apart a ha b hb oldAxis diff) ht.1.1 hu.1.1
  subst b
  have same_link {j k : Entry × Entry} (hj : j ∈ links G) (hk : k ∈ links G)
      (start : j.1 = k.1) (tj : t ∈ J j) (tk : t ∈ J k) : j = k := by
    by_contra diff
    exact Set.disjoint_left.mp
      (apart j hj k hk (congrArg Prod.snd start)
        (congrArg (fun p : Entry => (physical p).2) start) diff) tj tk
  have high : z = y := same_link hz hy (aPos.symm.trans bPos) ht.1.2 hu.1.2
  have low : z' = y' := same_link hz' hy' (aNeg.symm.trans bNeg) ht.2 hu.2
  subst y y'
  exact ne rfl

end Lax610153Proofs
