import Lax610153.MixedCost

/-!
---
title: The mixed update and its omission scores
type: definition
---
Keep protected pairs for the loss account. At a fresh endpoint
the score measures the active formal path through the opposite
copy. This path contains every transferred protected journey from
that copy. A saved cycle never touches a fresh pair.
-/
namespace Lax610153.MixedUpdate
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.CycleDivision Lax610153.StripFamily Lax610153.MixedCost
open Lax610153.Required Lax610153.Deletions Lax610153.WindowTests
open Lax610153.Spines Lax610153.Combs Lax610153.LocalStrips
variable {ι : Type} {T : Source B}

def omission (F E : Walks.System) (M N : Fin m → Layer s) :=
  ∃ (D : Fin m → Set (Slice s)) (p : Scores m) (w : Tick → Fin m),
    let U := fun v => active (M v) F (D v)
    (∀ v, Division (M v).rings F (D v)) ∧
    Lengths F U (fun v => certified (M v)) p w ∧
    (∀ v x, p v x = p (w x) x → w x ≤ v) ∧
    (∀ v x y, E x y ∨ E y x → ∀ n,
      (n ≤ p v (other x) ↔ ∃ t, journey (moved F (U v)) n (other x) t) ∧
      (∀ t, journey (moved F (protectedPairs (M v))) n (other x) t → n ≤ p v (other x)))

structure Updated [DecidableEq ι] (q t : State ι) (r : Record A m s) (u : Record T m s)
    (F E : Walks.System) (M N : Fin m → Layer s) (budget : ℕ) : Prop where
  output : valid u N budget
  insertions : omission F E M N
  carried : ∀ v x y, moved F (protectedPairs (M v)) x y → protectedPairs (N v) x y
  retained : ∀ v j, represented A r.R (protectedPairs (M v)) j → j ∉ discarded T →
    represented T u.R (protectedPairs (N v)) j
  finite : ∀ v, (losses A T u.R (fun i => protectedPairs (N i)) v).Finite
  loss : s * (∑ v, (losses A T u.R (fun i => protectedPairs (N i)) v).ncard) ≤
    (4*s) * (q.free \ t.free).card
  charge : s * (∑ v, missingPairs u N v) ≤
    s * (∑ v, missingPairs r M v) + (4*s) * (q.free \ t.free).card +
      (s*m*64) * T.M.ncard

end Lax610153.MixedUpdate
