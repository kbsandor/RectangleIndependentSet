import Lax610153.Children

/-!
---
title: Transfer and opposite pairings after subdivision
type: definition
---
One entry on the new side is a child panel and a designated rod.
The hulls are taken in physical coordinates, including singleton
intervals. The functions reading these coordinates are unclamped.
Transfers from old spines and pairings on new spines use disjoint
sets of rods.
-/
namespace Lax610153.Refinement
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
open Lax610153.Children

variable {B : Cell} {A : Source B} {N : Layout B}

def links (G : Children.Family A N) : Set (Entry × Entry) :=
  {z | z.2.1 ∈ G.U ∧ z.1.2 = z.2.2 ∧
    feeds A N (G.host z.2.1) (G.part z.2.1) z.2.2 z.1.1}

def returning (G : Children.Family A N) (z : Entry × Entry) : Set ℝ :=
  (fun w : Stroke => w.tip.rod.bar.level) ''
    {w ∈ (G.part z.2.1).arms | z.2.2.label = w.tip.rod.label ∧ past A z.1.1 w}

def meetings (G : Children.Family A N) (H : Entry → Set ℝ) : Set (Entry × Entry) :=
  {z | z.1 ∈ entries G.U G.ports ∧ z.2 ∈ entries G.U G.ports ∧ z.1.2 = z.2.2 ∧
    z.1.2 ∉ A.M ∧ (physical z.1).2 = true ∧ (physical z.2).2 = false ∧
    (H z.1 ∩ H z.2).Nonempty}

def paired (G : Children.Family A N) (z : Entry × Entry) : Set ℝ :=
  {t | ∃ w ∈ (G.part z.1.1).arms, ∃ u ∈ (G.part z.2.1).arms,
    w.tip.rod = u.tip.rod ∧ w.tip.high = true ∧ u.tip.high = false ∧
    z.1.2.label = w.tip.rod.label ∧ w.tip.rod.bar.level = t}

structure BaseIntervals (G : Children.Family A N) (H : Entry → Set ℝ) : Prop where
  bounds : ∀ z ∈ entries G.U G.ports, Hull (G.bases z) (H z) ∧ (H z).Nonempty ∧
    H z ⊆ interior (port (G.host z.1) z.2)
  disjoint : ∀ z ∈ entries G.U G.ports, ∀ y ∈ entries G.U G.ports,
    physical z = physical y → z ≠ y → Disjoint (H z) (H y)

structure Transfers (G : Children.Family A N) (H : Entry → Set ℝ)
    (J : Entry × Entry → Set ℝ) : Prop where
  finite : (links G).Finite
  count : (links G).ncard ≤ 2 * G.U.ncard
  intervals : ∀ z ∈ links G, Hull (returning G z) (J z) ∧ (J z).Nonempty ∧
    J z ⊆ interior (port z.1.1 z.1.2) ∧ J z ⊆ H z.2 ∧
    Correspondence (priorReading A z.1) (G.clockAt z.2) (J z)
  matching : PartialMatching (graphOf (links G) J (priorReading A) G.clockAt)
  coherent : Coherent (graphOf (links G) J (priorReading A) G.clockAt)
  actual : ∀ C ∈ A.U, ∀ K ∈ G.U, ∀ u ∈ carried A.M A.E C, ∀ w ∈ (G.part K).arms,
    u.tip = w.tip → ∃ i ∈ A.P C, i ∈ G.ports K ∧ i.label = w.tip.rod.label ∧
      graphOf (links G) J (priorReading A) G.clockAt
        ((C,i),(A.m C).time u) ((K,i),(G.part K).m.time w)

structure Pairings (G : Children.Family A N) (H : Entry → Set ℝ)
    (J : Entry × Entry → Set ℝ) : Prop where
  finite : (meetings G H).Finite
  count : (meetings G H).ncard ≤ 4 * G.U.ncard
  intervals : ∀ z ∈ meetings G H, Hull (paired G z) (J z) ∧ J z ⊆ H z.1 ∩ H z.2 ∧
    Correspondence (G.clockAt z.1) (G.clockAt z.2) (J z)
  matching : PartialMatching (graphOf (meetings G H) J G.clockAt G.clockAt)
  actual : ∀ C ∈ G.U, ∀ K ∈ G.U, ∀ w ∈ (G.part C).arms, ∀ u ∈ (G.part K).arms,
    w.tip.rod = u.tip.rod → w.tip.high = true → u.tip.high = false →
    ∀ i ∈ N.M, i ∉ A.M → i.label = w.tip.rod.label →
    i ∈ G.ports C ∧ i ∈ G.ports K ∧ graphOf (meetings G H) J G.clockAt G.clockAt
      ((C,i),(G.part C).m.time w) ((K,i),(G.part K).m.time u)

end Lax610153.Refinement
