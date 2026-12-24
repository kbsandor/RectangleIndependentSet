import Lax610153.Refinement

/-!
---
title: Two bounded time copies per panel
type: definition
---
Every panel receives both Boolean indices. A port takes one index for
the entire interval. Unused indices remain dummy copies. Graphs use
the same port name and time as the physical matching, with the port
replaced by its assigned index.
-/
namespace Lax610153.TimeRanges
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

abbrev Tick := (Set Cell × ℝ) × Bool

structure Ranges where
  lo : Set Cell → ℝ
  hi : Set Cell → ℝ
  index : Entry → Bool

def inside (R : Ranges) (x : Copy) : Prop := x.2 ∈ Set.Ioo (R.lo x.1.1) (R.hi x.1.1)

def stamp (R : Ranges) (x : Copy) : Tick :=
  (Lax610153.Copies.position x, R.index x.1)

def live (U : Set (Set Cell)) (P : Set Cell → Set Rod) (R : Ranges) (x : Copy) : Prop :=
  x.1 ∈ entries U P ∧ inside R x

def dummy (P : Set Cell → Set Rod) (R : Ranges) (z : Tick) : Prop :=
  ¬ ∃ i ∈ P z.1.1, R.index (z.1.1,i) = z.2

def encode (R T : Ranges) (f : Copy → Copy → Prop) (a b : Tick) : Prop :=
  ∃ x y, f x y ∧ stamp R x = a ∧ stamp T y = b

def preservesPositions (F : Tick → Tick → Prop) : Prop :=
  ∀ x y z w, F x y → F z w → y.1 = w.1 → x.1 = z.1

structure Within (U : Set (Set Cell)) (P : Set Cell → Set Rod)
    (W : Set Cell → Set Stroke) (m : Set Cell → Motion)
    (span : Entry → Set ℝ) (R : Ranges) : Prop where
  range : ∀ C ∈ U, R.lo C < R.hi C
  events : ∀ C ∈ U, ∀ w ∈ W C, (m C).time w ∈ Set.Ioo (R.lo C) (R.hi C)
  readings : ∀ z ∈ entries U P, ∀ t ∈ span z, inside R (z,(m z.1).readPort z.2 t)
  tails : ∀ C ∈ U, ∀ t ∉ Set.Ioo (R.lo C) (R.hi C), (m C).cutAt t = ∅
  injective : ∀ C ∈ U, Set.InjOn (fun i => R.index (C,i)) (P C)

variable {B : Cell} {A : Source B} {N : Layout B}

structure Bounded (G : Children.Family A N) (H : Entry → Set ℝ)
    (J L : Entry × Entry → Set ℝ) (R T : Ranges) : Prop where
  old : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R
  current : Within G.U G.ports (fun C => (G.part C).arms)
    (fun C => (G.part C).m) (fun z => port (G.host z.1) z.2) T
  linksIn : ∀ x y, graphOf (links G) J (priorReading A) G.clockAt x y →
    live A.U A.P R x ∧ live G.U G.ports T y
  pairsIn : ∀ x y, graphOf (meetings G H) L G.clockAt G.clockAt x y →
    live G.U G.ports T x ∧ live G.U G.ports T y
  transfer : PartialMatching (encode R T (graphOf (links G) J (priorReading A) G.clockAt))
  positions : preservesPositions (encode R T (graphOf (links G) J (priorReading A) G.clockAt))
  pairing : PartialMatching (encode T T (graphOf (meetings G H) L G.clockAt G.clockAt))

end Lax610153.TimeRanges
