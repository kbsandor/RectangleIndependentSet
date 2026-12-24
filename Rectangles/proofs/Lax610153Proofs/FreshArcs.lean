import Lax610153.Intervals
import Lax610153Proofs.GeometricTransfer

/-!
# Fresh pairings represented as directed spine intervals
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions Lax610153.Groups
open Lax610153.Transfer Lax610153.Copies Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Children Lax610153.Refinement Lax610153.Transport
open Lax610153.TimeRanges Lax610153.Update Lax610153.Intervals Lax610153.Combs

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {T : Source B} {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q : State ι} {d : ℕ}

private theorem next_reading (step : GeometricStep S q d G T H J L) (z : Entry) (x : ℝ) :
    priorReading T z x = G.clockAt z x := by
  rw [priorReading, step.next.motions]
  rfl

theorem fresh_arcs (step : GeometricStep S q d G T H J L) (V : Ranges) :
    (added G H L).Finite ∧ (added G H L).ncard ≤ (meetings G H).ncard ∧
    (∀ e ∈ added G H L, ValidArc T e ∧ e.pos.2 ∉ A.M) ∧
    (∀ e ∈ added G H L, ∀ f ∈ added G H L,
      e.pos.2 = f.pos.2 → e ≠ f → Disjoint e.span f.span) ∧
    (∀ a b, Lax610153.Walks.fresh G H L V a b ↔ directed T V (added G H L) a b) := by
  have sub : Live (meetings G H) L ⊆ meetings G H := fun _ hz => hz.1
  have finite := step.pairing.finite.subset sub
  refine ⟨finite.image _, (Set.ncard_image_le finite).trans
    (Set.ncard_le_ncard sub step.pairing.finite), ?_, ?_, ?_⟩
  · rintro e ⟨z, ⟨hz, nonempty⟩, rfl⟩
    obtain ⟨hull, both, _⟩ := step.pairing.intervals z hz
    obtain ⟨pos, neg, same, freshAxis, high, low, _⟩ := hz
    obtain ⟨l, _, r, _, lr, eq⟩ := hull.2.resolve_left nonempty.ne_empty
    refine ⟨⟨?_, ?_, same, high, low, ⟨l, r, lr, eq⟩, ?_⟩, freshAxis⟩
    · rw [step.next.groups, step.next.ports]
      exact pos
    · rw [step.next.groups, step.next.ports]
      exact neg
    · exact fun _ hx => ⟨interior_hull step.hulls pos (both hx).1,
        interior_hull step.hulls neg (both hx).2⟩
  · rintro e ⟨z, ⟨hz, _⟩, rfl⟩ f ⟨y, ⟨hy, _⟩, rfl⟩ same ne
    have diff : z ≠ y := fun eq => ne (congrArg (fun w : Entry × Entry => Arc.mk w.1 w.2 (L w)) eq)
    exact (meetings_disjoint step.hulls hz hy same diff).mono
      (step.pairing.intervals _ hz).2.1 (step.pairing.intervals _ hy).2.1
  · intro a b
    constructor
    · rintro ⟨⟨i, t⟩, ⟨j, u⟩, ⟨meet, x, hx, ht, hu⟩, ha, hb⟩
      change G.clockAt i x = t at ht
      change G.clockAt j x = u at hu
      subst t u
      refine ⟨⟨i, j, L (i,j)⟩, ⟨(i,j), ⟨meet, ⟨x, hx⟩⟩, rfl⟩, x, hx, ?_, ?_⟩
      · simpa only [readAt, next_reading step] using ha
      · simpa only [readAt, next_reading step] using hb
    · rintro ⟨e, ⟨z, ⟨meet, _⟩, rfl⟩, x, hx, ha, hb⟩
      refine ⟨(z.1, G.clockAt z.1 x), (z.2, G.clockAt z.2 x), ⟨meet, x, hx, rfl, rfl⟩, ?_, ?_⟩
      · simpa only [readAt, next_reading step] using ha
      · simpa only [readAt, next_reading step] using hb

end Lax610153Proofs
