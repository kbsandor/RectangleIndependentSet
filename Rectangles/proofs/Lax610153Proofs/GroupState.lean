import Lax610153.GroupSweep
import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.AxisTree
import Lax610153Proofs.TreeGraft

/-! The leaves of the partial tree are clipped slabs. Only reflex
positions can be inherited at future regularized intersections. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees
open scoped Classical

variable {ι : Type}

structure GroupState (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (G : ℕ)
    (F : Finset Region) (a : ℕ) (H : Set Region) (old M : Finset Point) : Prop where
  tree : RegionTree (10^100*G^8) (boxSet B) H
  finite : H.Finite
  located : ∀ i ∈ V, ∃ P ∈ H, points (S i) ⊆ interior P
  mark : ∀ Q ∈ F, ∃ x ∈ M, x ∈ interior Q
  small : old.card ≤ a
  within : ∀ x ∈ old, x ∈ interior (boxSet B)
  leaves : ∀ P ∈ H, IsRegion P ∧ sides P ≤ 512*G^2 ∧
    {p | reflexAt P p}.ncard ≤ 2*G ∧
    (M.filter (· ∈ interior P)).card ≤ G ∧
    (∀ p ∈ interior (boxSet B), reflexAt P p → p ∈ old)

def CurrentGroups (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (G : ℕ)
    (F : Finset Region) (a : ℕ) := ∃ H old M, GroupState B S V G F a H old M

end Lax610153Proofs
