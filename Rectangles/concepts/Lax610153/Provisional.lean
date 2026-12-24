import Lax610153.Copies

/-!
---
title: Provisional panels and free contacts along cuts
type: definition
---
The three cases are a set-aside rectangle, a straight chain and
a perpendicular chain. Cuts are taken inside open panels. For the
bound, count all contacts on the covering closed segments as well.
-/

namespace Lax610153.Provisional
open Lax610153.Definitions Lax610153.Groups Lax610153.Panels Lax610153.Sectors
open Lax610153.Shapes Lax610153.ChainShapes Lax610153.Spines Lax610153.Extensions
open Lax610153.Schedules Lax610153.Sweeps Lax610153.Pieces Lax610153.Mixed
open Lax610153.Combs Lax610153.Copies Lax610153.Transfer Lax610153.PanelLemma
open Lax610153.Orders Lax610153.Patterns Lax610153.Atlas Lax610153.Regions

def Realizes (M : Set Rod) (E : Set Stroke) (C : Set Cell) (L : Cell → Labels)
    (time : Stroke → ℝ) (read : Rod → ℝ → ℝ) (cuts : ℝ → Region) : Prop :=
  (∃ R, C = {R} ∧ carried M E C = ∅ ∧ cuts = crossCut true R.x.lo R.x.hi R.y.lo R.y.hi) ∨
  (∃ v l r b t, Straight C L v l r b t ∧ time = (fun w => w.tip.rod.bar.level) ∧
    read = (fun _ => id) ∧ cuts = crossCut v l r b t) ∨
  (∃ o a l r, ∃ f : ℝ ≃o ℝ, Bent C L o a l r ∧ 0 < l.1 ∧ 0 < l.2 ∧
    (∀ R ∈ C, ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v) ∧
    formulas f ∧ piecewise f ∧ (∀ w ∈ carried M E C,
      passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)) ∧
    time = (fun w => event f (sideOf w) (baseCoord o a w)) ∧
    read = clock o a f ∧ cuts = moving o a l r f)

def CutBound {ι : Type} (S : ι → Segment) (A : Finset ι) (d : ℕ) (K : Region) : Prop :=
  ∃ G : Finset Segment, G.card ≤ 2 ∧ Covers K G ∧
    ∑ s ∈ G, (contacts S A s).card ≤ 12 * (d + 2)

structure Stage {ι : Type} (S : ι → Segment) (d : ℕ) (q : State ι) (B : Cell)
    (D M : Set Rod) (E : Set Stroke) (F : Finset Cell) (L : Cell → Labels)
    (U : Set (Set Cell)) (P : Set Cell → Set Rod) (times : Set Cell → Stroke → ℝ)
    (read : Entry → ℝ → ℝ) (cuts : Set Cell → ℝ → Region) : Prop where
  plan : Plan B D M E F L
  panels : PanelTiling B D M E F U P
  timed : Timed M E U P times read cuts
  shapes : ∀ C ∈ U, Realizes M E C L (times C) (fun i => read (C,i)) (cuts C)
  boundary : ∀ C ∈ U, ∀ s : Segment, points s ⊆ frontier (area C) →
    (contacts S q.free s).card ≤ 4 * (d + 2)
  across : ∀ C ∈ U, ∀ t, CutBound S q.free d (cuts C t)

end Lax610153.Provisional
