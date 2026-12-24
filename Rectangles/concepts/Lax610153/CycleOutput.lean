import Lax610153.CycleCosts

/-!
---
title: The output of insertion into transferred paths
type: definition
---
The retained rows are computed from all central occurrences of the
selected oriented phases. The path tiling is on the exact complement
of these rows. Walks on a cyclic strip may use either direction and
repeat, up to the manuscript length limit.
-/
namespace Lax610153.CycleOutput
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.StripBounds Lax610153.Versions Lax610153.Strips
open Lax610153.CycleRows Lax610153.CycleCosts Lax610153.PhaseCharts Lax610153.Traversals
open Lax610153.WindowTests Lax610153.ReturnTests Lax610153.Deletions
open Lax610153.Availability Lax610153.LocalStrips Lax610153.ReturnBands
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.ItineraryWindows
open scoped Classical
variable {B : Cell} {T : Source B} {m s : ℕ} {α : Type}

noncomputable def pathCost (out : Record T m s) (k a b y z : ℕ) :=
  (base s*(k+1)+1)^2 *
    (24*(residualCost out k a b y z + 2*cycleCost s k y z + 2*out.D.ncard) + 12*T.U.ncard)

def cyclicWalk (P E : Walks.System) (name : Edge → α × α) (positive : α × α → Prop)
    (r : Fin s) (n : ℕ) (a : ℕ → Tick) :=
  ∃ f p l h num, chosenRow P E name Prod.swap positive s f p l h num ∧
    n ≤ s*l ∧
    let D := trimmed (bases P E name s f) h num r
    follows (fun x y => returnsOn P D l x y ∨ returnsOn P D l y x) n a

variable [Fintype α]
def allowed (F E : Walks.System) (U : Systems m) (w : Tick → Fin m)
    (names : Fin m → Edge → α × α) (ch : Deletions.Choice m s (Alphabet s (α × α)))
    (v : Fin m) (n : ℕ) (a : ℕ → Tick) :=
  follows (residual F E U w names ch v) n a ∨
    cyclicWalk (prior F E U w v) (newly E w v) (names v)
      (goodBank (kept E w v) (names v)) (ch.shift v) n a

def packed (out : Record T m s) (F E : Walks.System) (U : Systems m) (w : Tick → Fin m)
    (names : Fin m → Edge → α × α) (ch : Deletions.Choice m s (Alphabet s (α × α)))
    (v : Fin m) (k a b y z : ℕ) :=
  let W := reserved F E U w names v (ch.shift v)
  let C := cycles F E U w names v (ch.shift v)
  let R := residual F E U w names ch v
  let D := actualTests s F E U w names
  W.Finite ∧ W.ncard ≤ cycleCost s k y z ∧
  (∀ K ∈ W, Band K ∧ K ⊆ states out) ∧
  (∀ I ∈ W, ∀ J ∈ W, ∀ x ∈ I, ∀ y ∈ J, x.1 = y.1 → I = J ∧ x = y) ∧
  (∀ x y, C x y → formal F E U w D ch v x y) ∧
  (∀ x y, inserted F E U w D ch v x y → C x y ∨ C y x ∨ R x y) ∧
  (∀ n a, allowed F E U w names ch v n a →
    follows (prior F E U w v) n a ∧ ((Finset.range n).filter (newAt E a)).card < base s) ∧
  Paired R ∧ ∃ V, Tiling (states out \ ⋃₀ copies W) R V ∧
    (locations V).ncard ≤ pathCost out k a b y z

end Lax610153.CycleOutput
