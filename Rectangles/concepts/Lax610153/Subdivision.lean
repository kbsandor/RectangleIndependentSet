import Lax610153.Predecessor

/-!
---
title: Time gaps within a provisional panel
type: definition
---
A layout records which motion was chosen on each chain. A strip of time
is allowed to be idle. Only events strictly between its ends are assigned
to it. The old and new drawings may use different extensions of a tip.
-/
namespace Lax610153.Subdivision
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

structure Layout (B : Cell) where
  D : Set Rod
  M : Set Rod
  E : Set Stroke
  F : Finset Cell
  L : Cell → Labels
  U : Set (Set Cell)
  P : Set Cell → Set Rod
  m : Set Cell → Motion
  plan : Plan B D M E F L
  til : PanelTiling B D M E F U P
  timed : Timed M E U P (fun C => (m C).time) (fun z => (m z.1).readPort z.2)
    (fun C => (m C).cutAt)
  valid : ∀ C ∈ U, (m C).valid
  region : ∀ C ∈ U, (m C).region = area C
  fits : ∀ C ∈ U, ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    supported w.tip x (area C) → (m C).fits w x
  realizes : ∀ C ∈ U, Realizes M E C L (m C).time (m C).readPort (m C).cutAt

variable {B : Cell}

abbrev Slot := ℝ × ℝ

noncomputable def reading (A : Layout B) (z : Entry) := (A.m z.1).readPort z.2

def holds (N : Layout B) (K : Set Cell) (s : Slot) : Set Stroke :=
  {w ∈ carried N.M N.E K | (N.m K).time w ∈ Set.Ioo s.1 s.2}

noncomputable def slice (N : Layout B) (K : Set Cell) (s : Slot) :=
  (N.m K).part s.1 s.2

def past (A : Source B) (C : Set Cell) (w : Stroke) : Prop :=
  ∃ u ∈ carried A.M A.E C, u.tip = w.tip

def fromPort (A : Source B) (N : Layout B) (K : Set Cell) (s : Slot) (i : Rod) (C : Set Cell) : Prop :=
  i ∈ N.P K ∧ C ∈ A.U ∧ ∃ w ∈ holds N K s, i.label = w.tip.rod.label ∧ past A C w

def oldMiss (A : Source B) (N : Layout B) (w : Stroke) : Prop :=
  w ∈ N.E ∧ ∃ u ∈ missed A.M A.E A.U, u.tip = w.tip

structure Partition (A : Source B) (N : Layout B) (K : Set Cell) (I : Set Slot) : Prop where
  finite : I.Finite
  ordered : ∀ s ∈ I, s.1 < s.2
  separate : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → s.2 ≤ t.1 ∨ t.2 ≤ s.1
  cover : (⋃ s ∈ I, (slice N K s).region) = area K
  events : ∀ w ∈ carried N.M N.E K, ∃ s ∈ I, w ∈ holds N K s
  single : ∀ s ∈ I, ∀ i C Q, fromPort A N K s i C → fromPort A N K s i Q → C = Q
  isolate : ∀ s ∈ I, ∀ w ∈ holds N K s, oldMiss A N w → ∀ v ∈ holds N K s, w = v


/-- Only the physical overlap intervals and their images in time are
needed for choosing gaps. -/
structure Overlay (A : Source B) (N : Layout B) (H : Entry × Entry → Set ℝ) : Prop where
  finite : (overlaps A.U A.P N.U N.P).Finite
  count : (overlaps A.U A.P N.U N.P).ncard ≤ 2 * A.U.ncard + 2 * N.U.ncard
  hull : ∀ z ∈ overlaps A.U A.P N.U N.P, Hull (sites A.M A.E z) (H z) ∧ H z ⊆ common z
  disjoint : ∀ z ∈ overlaps A.U A.P N.U N.P, ∀ y ∈ overlaps A.U A.P N.U N.P,
    physical z.1 = physical y.1 → z ≠ y → Disjoint (H z) (H y)
  maps : ∀ z ∈ overlaps A.U A.P N.U N.P, Correspondence (priorReading A z.1) (reading N z.2) (H z)

end Lax610153.Subdivision
