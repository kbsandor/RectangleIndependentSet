import Lax610153.TimeRanges

/-!
---
title: The geometric transfer at consecutive thresholds
type: definition
---
The next source uses the actual children, ports and clocks.
The size parameter of the previous tiling is its panel count plus
its missed arms. Each meeting or link contributes at most one
interval, possibly a singleton. Counts include even empty meetings.
-/
namespace Lax610153.Update
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.Subdivision
open Lax610153.Predecessor Lax610153.Children Lax610153.Refinement
open Lax610153.TimeRanges

variable {B : Cell} {A : Source B} {N : Layout B}

/-- The next step receives these very panels. -/
structure Next (G : Children.Family A N) (T : Source B) : Prop where
  drawing : T.D = N.D
  marks : T.M = N.M
  strokes : T.E = N.E
  groups : T.U = G.U
  ports : T.P = G.ports
  motions : T.m = fun C => (G.part C).m
  arms : ∀ C ∈ T.U, carried T.M T.E C = (G.part C).arms
  exceptions : missed T.M T.E T.U = missed N.M N.E N.U

variable {ι : Type}

structure GeometricStep (S : ι → Segment) (q : State ι) (d : ℕ)
    (G : Children.Family A N) (T : Source B)
    (H : Entry → Set ℝ) (J L : Entry × Entry → Set ℝ) : Prop where
  next : Next G T
  hulls : BaseIntervals G H
  transfer : Transfers G H J
  pairing : Pairings G H L
  bounded : ∃ R V, Bounded G H J L R V
  exclusive : ∀ b c p r, graphOf (links G) J (priorReading A) G.clockAt b c →
    graphOf (meetings G H) L G.clockAt G.clockAt p r → c ≠ p ∧ c ≠ r
  geometry : ∀ C ∈ T.U, IsRegion (area C) ∧ sides (area C) ≤ 32 ∧
    (protrusions T.M T.E C).ncard ≤ 2
  sidesFree : ∀ C ∈ T.U, ∀ s : Segment, points s ⊆ frontier (area C) →
    (contacts S q.free s).card ≤ 18 * (d + 2)
  cutsFree : ∀ C ∈ T.U, ∀ t, CutBound S q.free d ((T.m C).cutAt t)
  count : previousSize T + (links G).ncard + (meetings G H).ncard ≤
    476 * previousSize A + 28624 * T.M.ncard

end Lax610153.Update
