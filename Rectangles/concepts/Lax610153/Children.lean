import Lax610153.Subdivision

/-!
---
title: Subdividing a panel while retaining its supported arms
type: definition
---
Each child has a genuine region swept by a motion and a list of
assigned arms. A time slot can give no region during idle time.
Two different sources give two rectangles and at most 32 other
rectangles. A child receiving two transfers uses the source clocks.
-/
namespace Lax610153.Children
open Lax610153.Predecessor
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

structure Child where
  m : Motion
  arms : Set Stroke

variable {B : Cell}

def active (N : Layout B) (K : Set Cell) (p : Child) (i : Rod) : Prop :=
  i ∈ N.P K ∧ ∃ w ∈ p.arms, i.label = w.tip.rod.label

def feeds (A : Source B) (N : Layout B) (K : Set Cell) (p : Child) (i : Rod) (C : Set Cell) : Prop :=
  i ∈ N.P K ∧ C ∈ A.U ∧ ∃ w ∈ p.arms, i.label = w.tip.rod.label ∧ past A C w

structure Ready (A : Source B) (N : Layout B) (K : Set Cell) (s : Slot) (p : Child) : Prop where
  valid : p.m.valid
  sub : p.m.region ⊆ (slice N K s).region
  assigned : p.arms ⊆ holds N K s
  fits : ∀ w ∈ p.arms, ∀ x, AtBase N.M w.tip.rod x → p.m.fits w x
  distinct : Set.InjOn p.m.time p.arms
  shared : ∀ i C j Q, feeds A N K p i C → feeds A N K p j Q →
    C = Q ∧ (i ≠ j → p.m.readPort = (A.m C).readPort)

structure Division (A : Source B) (N : Layout B) (K : Set Cell) (s : Slot) (J : Set Child) : Prop where
  finite : J.Finite
  count : J.ncard ≤ 34
  ready : ∀ p ∈ J, Ready A N K s p
  cover : (⋃ p ∈ J, p.m.region) = (slice N K s).region
  apart : J.PairwiseDisjoint (fun p => interior p.m.region)
  retain : ∀ w ∈ holds N K s, ∃ p ∈ J, w ∈ p.arms
  unique : ∀ p ∈ J, ∀ r ∈ J, ∀ i, active N K p i → active N K r i → p = r

/-- A finite refinement indexed by the actual groups of boxes. -/
structure Family (A : Source B) (N : Layout B) where
  U : Set (Set Cell)
  host : Set Cell → Set Cell
  slot : Set Cell → Slot
  part : Set Cell → Child
  finite : U.Finite
  count : U.ncard ≤ 34 * (2 * (A.U.ncard + (missed A.M A.E A.U).ncard) + 3 * N.U.ncard)
  parent : ∀ C ∈ U, host C ∈ N.U
  interval : ∀ C ∈ U, (slot C).1 < (slot C).2
  ready : ∀ C ∈ U, Ready A N (host C) (slot C) (part C)
  boxes : ∀ C ∈ U, C.Finite ∧ C.ncard ≤ 2 ∧ (∀ R ∈ C, proper R) ∧
    (interior (area C)).Nonempty ∧ area C = (part C).m.region
  cover : ∀ z ∈ boxSet B, ∃ C ∈ U, z ∈ area C
  apart : U.PairwiseDisjoint (fun C => interior (area C))
  retain : ∀ K ∈ N.U, ∀ w ∈ carried N.M N.E K, ∃ C ∈ U, host C = K ∧ w ∈ (part C).arms
  runs : ∀ C ∈ U, ∀ Q ∈ U, C ≠ Q → host C = host Q →
    ∀ i, active N (host C) (part C) i → active N (host Q) (part Q) i →
      (slot C).2 ≤ (slot Q).1 ∨ (slot Q).2 ≤ (slot C).1

namespace Family

def ports {A : Source B} {N : Layout B} (G : Family A N) (C : Set Cell) :=
  {i | active N (G.host C) (G.part C) i}

noncomputable def clockAt {A : Source B} {N : Layout B} (G : Family A N) (z : Entry) :=
  (G.part z.1).m.readPort z.2

def bases {A : Source B} {N : Layout B} (G : Family A N) (z : Entry) :=
  (fun w : Stroke => w.tip.rod.bar.level) '' {w ∈ (G.part z.1).arms | z.2.label = w.tip.rod.label}

end Family

end Lax610153.Children
