import Lax610153.CyclicStrip
import Lax610153Proofs.IntactClock
import Lax610153Proofs.TrimBand

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Transfer Lax610153.Refinement Lax610153.TimeRanges
open Lax610153.Walks Lax610153.Bands Lax610153.ItineraryWindows
open Lax610153.PositionTests Lax610153.CyclicStrip

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ} {R V : Ranges}

/-- Restriction to a whole-block window and transfer through a single test
per row preserve the regular cycle on its original parameter. -/
theorem transport_clock {s : ℕ} {C : Cycle s} (reg : Regular C)
    {W : Set ℝ} (whole : wholePart C W)
    (tr : Transfers G H J) (bnd : Bounded G H J L R V)
    {partition : Set Cell → Set (Set ℝ)} (tests : TestPartition G J R V partition)
    (state : ∀ i < C.len, ∀ x ∈ C.base, (C.row i x).1.1 ∈ A.U ∧
      time (C.row i x) ∈ Set.Icc (R.lo (C.row i x).1.1) (R.hi (C.row i x).1.1))
    (constant : ∀ x ∈ part C W, ∀ y ∈ part C W, ∀ i < C.len,
      ∃ T ∈ partition (C.row i x).1.1, time (C.row i x) ∈ T ∧ time (C.row i y) ∈ T)
    (keep : intact C W (change G J R V)) :
    Regular (transport C W (change G J R V)) ∧ carries C W (change G J R V) := by
  let F := change G J R V
  obtain ⟨baseBand, baseTimes⟩ := trim_band reg.band W whole.2.1 whole.2.2.1 whole.1
  obtain ⟨x₀, hx₀⟩ := baseBand.nonempty
  have rows (i : ℕ) (hi : i < C.len) :
      LocalMap (C.row i '' part C W) (mate F) ∧
        ∀ x ∈ C.row i '' part C W, F x (mate F x) ∧ F (other x) (other (mate F x)) := by
    let panel := (C.row i x₀).1.1
    have hp : panel ∈ A.U := (state i hi x₀ hx₀.1).1
    obtain ⟨T, hT, atT, _⟩ := constant x₀ hx₀ x₀ hx₀ i hi
    have within : ∀ y ∈ part C W, time (C.row i y) ∈ T := by
      intro y hy
      obtain ⟨U, hU, atU, yt⟩ := constant x₀ hx₀ y hy i hi
      have same : T = U := by
        by_contra different
        exact Set.disjoint_left.mp (tests.apart panel hp hT hU different) atT atU
      exact same ▸ yt
    refine intact_clock tr bnd tests hp
      (trimmed_row reg.band W whole.2.1 whole.2.2.1 whole.1 (reg.maps i hi)) ?_ hT ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ((reg.maps i hi).fixed y hy.1 x₀ hx₀.1).1
    · rintro _ ⟨y, hy, rfl⟩
      exact within y hy
    · rintro _ ⟨y, hy, rfl⟩
      exact keep i hi y hy
  have copied : carries C W F := by
    intro i hi x hx
    exact (rows i hi).2 _ (Set.mem_image_of_mem _ hx)
  refine ⟨⟨baseBand, reg.positive, ?_, ?_, reg.numbering, ?_⟩, copied⟩
  · intro i hi
    have old := reg.maps i hi
    have new := (rows i hi).1
    obtain ⟨a, ac, ar⟩ := old.read
    obtain ⟨b, bc, br⟩ := new.read
    refine ⟨?_, fun t => b (a t), clock_comp ac bc, ?_⟩
    · intro x hx y hy
      exact new.fixed _ (Set.mem_image_of_mem _ hx) _ (Set.mem_image_of_mem _ hy)
    · intro x hx
      change time (mate F (C.row i x)) = b (a (time x))
      rw [br _ (Set.mem_image_of_mem _ hx), ar x hx.1]
  · intro i hi j hj x hx y hy equal
    exact reg.unique i hi j hj x hx.1 y hy.1
      (bnd.positions _ _ _ _ (copied i hi x hx).1 (copied j hj y hy).1 equal)
  · change ∀ z ∈ time '' part C W, Lax610153.Returns.block C.h C.num s C.shift z ⊆
      time '' part C W
    change time '' part C W = W at baseTimes
    rw [baseTimes]
    exact whole.2.2.2

end Lax610153Proofs
