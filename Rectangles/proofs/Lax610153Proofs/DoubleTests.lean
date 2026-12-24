import Lax610153.PositionTests
import Lax610153Proofs.ClosedOverlay
import Lax610153Proofs.GeometricTransfer

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Transfer Lax610153.TimeRanges
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Refinement
open Lax610153.Intervals Lax610153.PositionTests

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {J : Entry × Entry → Set ℝ}

/-- Double arrivals use opposite indices in the same target panel. Their
count is controlled by the closed interval overlay on target panels. -/
theorem double_tests {V : Ranges} (fin : (links G).Finite)
    (iv : ∀ z ∈ links G, interval (arrives G J z))
    (apart : ∀ z y, z ∈ links G → y ∈ links G → z.2.1 = y.2.1 →
      V.index z.2 = V.index y.2 → z ≠ y → Disjoint (arrives G J z) (arrives G J y)) :
    (doubles G J V).Finite ∧ (doubles G J V).ncard ≤ 2 * (links G).ncard := by
  let X : Set Link := {z ∈ links G | V.index z.2 = true}
  let Y : Set Link := {z ∈ links G | V.index z.2 = false}
  let target (z : Link) := z.2.1
  have subX : X ⊆ links G := fun _ hz => hz.1
  have subY : Y ⊆ links G := fun _ hz => hz.1
  have finX := fin.subset subX
  have finY := fin.subset subY
  let O : Set (Link × Link) :=
    {p | p.1 ∈ X ∧ p.2 ∈ Y ∧ target p.1 = target p.2 ∧
      (arrives G J p.1 ∩ arrives G J p.2).Nonempty}
  have eq : doubles G J V = O := by
    ext p
    constructor
    · rintro ⟨hp, hq, ht, hf, same, meets⟩
      exact ⟨⟨hp, ht⟩, ⟨hq, hf⟩, same, meets⟩
    · rintro ⟨⟨hp, ht⟩, ⟨hq, hf⟩, same, meets⟩
      exact ⟨hp, hq, ht, hf, same, meets⟩
  have count : O.ncard ≤ X.ncard + Y.ncard :=
    keyed_closed finX finY (arrives G J) (arrives G J) target target
      (fun z hz => iv z hz.1) (fun z hz => iv z hz.1)
      (fun z y hz hy same ne => apart z y hz.1 hy.1 same (hz.2.trans hy.2.symm) ne)
      (fun z y hz hy same ne => apart z y hz.1 hy.1 same (hz.2.trans hy.2.symm) ne)
  have countX := Set.ncard_le_ncard subX fin
  have countY := Set.ncard_le_ncard subY fin
  rw [eq]
  exact ⟨(finX.prod finY).subset (fun _ hp => ⟨hp.1, hp.2.1⟩), count.trans (by omega)⟩

end Lax610153Proofs
