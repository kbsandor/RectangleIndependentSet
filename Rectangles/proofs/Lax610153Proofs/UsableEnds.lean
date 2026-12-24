import Lax610153Proofs.ActiveProjection
import Lax610153Proofs.ActiveScores

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability
open Lax610153.StripFamily Lax610153.CycleDivision Lax610153.Copies

/-- A protected journey whose starting position lies outside the saved rings
can use only active transferred pairs. -/
theorem protected_journey_active {B : Cell} {A : Source B} {m s z : ℕ}
    {r : Record A m s} {M : Layer s} {D : Set (Slice s)} {F E : Lax610153.Walks.System}
    (ready : Ready r M z) (div : Division M.rings F D)
    (mf : PartialMatching F) (pres : preservesPositions F)
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    {n : ℕ} {x y : Tick}
    (starts : ¬ onRing (frozen F D) x)
    (run : journey (moved F (protectedPairs M)) n x y) :
    journey (moved F (active M F D)) n x y := by
  have reverse := (active_pair ready div).1.reverse
  induction n generalizing x with
  | zero => exact run
  | succ n ih =>
    obtain ⟨t, first, rest⟩ := run
    rcases protect_transfer div mf first with go | ⟨C, hC, _, _, guardEdge⟩
    · have back : moved F (active M F D) (other t) x := by
        obtain ⟨u, v, hu, hv, e⟩ := go
        exact ⟨v, u, hv, hu, reverse u v e⟩
      have away : ¬ onRing (frozen F D) (other t) :=
        frozen_away ready div pres dis (Or.inl back)
      exact ⟨t, go, ih (fun ht => away ht) rest⟩
    · obtain ⟨u, hu, i, hi, eq⟩ := edge_position guardEdge
      exact (starts ⟨C, hC, u, hu.1, i, hi, eq⟩).elim

/-- The omission score at a fresh edge's usable end measures active transferred
journeys and bounds every protected journey beginning there. -/
theorem usable_end {B : Cell} {A : Source B} {m s z : ℕ}
    {r : Record A m s} {F E : Lax610153.Walks.System}
    (M : Fin m → Layer s) (D : Fin m → Set (Slice s))
    (ready : ∀ v, Ready r (M v) z) (div : ∀ v, Division (M v).rings F (D v))
    (mf : PartialMatching F) (pres : preservesPositions F) (proj : Projects F)
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    {p : Scores m} {w : Tick → Fin m}
    (len : Lengths F (fun v => active (M v) F (D v)) (fun v => certified (M v)) p w)
    (v : Fin m) (x y : Tick) (edge : E x y ∨ E y x) (n : ℕ) :
    (n ≤ p v (other x) ↔ ∃ t, journey (moved F (active (M v) F (D v))) n (other x) t) ∧
    (∀ t, journey (moved F (protectedPairs (M v))) n (other x) t → n ≤ p v (other x)) := by
  have exactScore := active_exact len (active_lift (ready v) (div v) mf pres proj) (other x) n
  refine ⟨exactScore, ?_⟩
  have starts : ¬ onRing (frozen F (D v)) (other x) := by
    rintro ⟨_, ⟨slice, hs, rfl⟩, atEnd⟩
    obtain ⟨u, _, preimage⟩ := transport_position hs.2.2 (a := x) atEnd
    exact dis u x y preimage edge
  exact fun t run => exactScore.mpr
    ⟨t, protected_journey_active (ready v) (div v) mf pres dis starts run⟩

end Lax610153Proofs
