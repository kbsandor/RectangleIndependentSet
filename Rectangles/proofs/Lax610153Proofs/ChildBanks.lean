import Lax610153.Children
import Lax610153Proofs.MotionParts
import Lax610153Proofs.PairingTheorem
import Lax610153Proofs.IndexedSum

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Regions Lax610153.Extensions
open Lax610153.Groups Lax610153.Patterns Lax610153.Panels Lax610153.Banks
open Lax610153.PanelLemma Lax610153.Transfer Lax610153.Subdivision Lax610153.Children

theorem child_subset {B : Cell} {A : Source B} {N : Layout B} {G : Family A N} {C : Set Cell}
    (hc : C ∈ G.U) : area C ⊆ area (G.host C) := by
  have parent := G.parent C hc
  rw [(G.boxes C hc).2.2.2.2, ← N.region (G.host C) parent]
  exact (G.ready C hc).sub.trans (part_valid (N.valid (G.host C) parent) (G.interval C hc).le).2

private theorem proper_box_not_two_banks {R : Cell} {i : Rod} (size : proper R)
    (pos : positive i R) (neg : negative i R) : False := by
  have lo := pos (R.x.lo, R.y.lo) ⟨⟨le_rfl, size.1.le⟩, le_rfl, size.2.le⟩
  have hi := neg (R.x.hi, R.y.hi) ⟨⟨size.1.le, le_rfl⟩, size.2.le, le_rfl⟩
  have wrong := hi.trans lo
  cases hv : i.bar.vertical
  · exact size.2.not_ge (by simpa [coord, hv] using wrong)
  · exact size.1.not_ge (by simpa [coord, hv] using wrong)

/-- Restricting to a nonempty child preserves the physical side of each
inherited port. -/
theorem child_bank {B : Cell} {A : Source B} {N : Layout B} {G : Family A N} {C : Set Cell} {i : Rod}
    (hc : C ∈ G.U) (hi : i ∈ G.ports C) : physical (C, i) = physical (G.host C, i) := by
  classical
  have contained := child_subset hc
  have inherit (W : Region) (bound : ∀ R ∈ G.host C, boxSet R ⊆ W) :
      ∀ R ∈ C, boxSet R ⊆ W := by
    intro R hr p hp
    obtain ⟨Q, hQ, hq⟩ := Set.mem_iUnion₂.mp (contained (Set.mem_iUnion₂.mpr ⟨R, hr, hp⟩))
    exact bound Q hQ hq
  have childPositive (positiveHost : ∀ R ∈ G.host C, positive i R) :
      ∀ R ∈ C, positive i R :=
    inherit {p | i.bar.level ≤ coord p i.bar.vertical} positiveHost
  have bank := (N.til.portData (G.host C) (G.parent C hc) i hi.1).2.2.1
  rcases bank with pos | neg
  · exact Prod.ext rfl ((decide_eq_true (childPositive pos)).trans (decide_eq_true pos).symm)
  · have childNegative : ∀ R ∈ C, negative i R :=
      inherit {p | coord p i.bar.vertical ≤ i.bar.level} neg
    obtain ⟨p, hp⟩ := (G.boxes C hc).2.2.2.1
    obtain ⟨R, hr, _⟩ := Set.mem_iUnion₂.mp (interior_subset hp)
    have size := (G.boxes C hc).2.2.1 R hr
    have notChild : ¬ ∀ R ∈ C, positive i R := fun positiveChild =>
      proper_box_not_two_banks size (positiveChild R hr) (childNegative R hr)
    have notHost : ¬ ∀ R ∈ G.host C, positive i R := fun pos => notChild (childPositive pos)
    simp [physical, notChild, notHost]

theorem child_entries {B : Cell} {A : Source B} {N : Layout B} (G : Family A N) :
    (entries G.U G.ports).Finite ∧ (entries G.U G.ports).ncard ≤ 2 * G.U.ncard := by
  apply indexed_const G.finite G.ports 2
  intro C hc
  obtain ⟨finite, card⟩ := N.til.portCount (G.host C) (G.parent C hc)
  have sub : G.ports C ⊆ N.P (G.host C) := fun _ hi => hi.1
  exact ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans card⟩

end Lax610153Proofs
