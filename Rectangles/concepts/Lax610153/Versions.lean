import Lax610153.Deletions

/-!
---
title: Common pairings and the available walks of each version
type: definition
---
These are the data carried by the pairing and loss arguments.
They do not specify a partition into strips. In particular the common
interval count does not include the rows needed to store a version.
-/
namespace Lax610153.Versions
open Lax610153.Groups Lax610153.Ports Lax610153.Sweeps Lax610153.Spines
open Lax610153.Combs Lax610153.Copies Lax610153.Transfer Lax610153.Extensions
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Predecessor
open Lax610153.Intervals Lax610153.Availability Lax610153.Deletions Lax610153.Required
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Update

variable {B : Cell} {m s : ℕ}

def base (s : ℕ) := 20 * s^3

structure Record (A : Source B) (m s : ℕ) where
  R : Ranges
  P : Walks.System
  D : Set Arc
  U : Systems m
  X : ListOfWalks m
  range : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R
  pairs : Paired P
  table : Presentation A R P D
  returns : increasingReturns P
  version : ∀ v, Paired (U v)
  sub : ∀ v a b, U v a b → P a b
  real : ∀ v a n, X v a n → ∃ y, journey (U v) n a y
  single : ∀ v a b, U v a b → X v a 1
  bound : invariant (base s) X

/-- The initial row is the whole (bounded) time interval of the frame. -/
structure Initial (A : Source B) (r : Record A m s) : Prop where
  rods : A.D = ∅
  marks : A.M = ∅
  strokes : A.E = ∅
  panel : A.U = {{B}}
  ports : A.P = fun _ => ∅
  height : A.m = fun _ => Slices.Motion.flat true B.x.lo B.x.hi B.y.lo B.y.hi
  rows : ∃ rows : Fin m → Set (Set Cell × Set ℝ), ∀ v,
    rows v = {({B},Set.Icc (r.R.lo {B}) (r.R.hi {B}))} ∧ (rows v).ncard = 1
  limits : r.R.lo {B} = B.y.lo ∧ r.R.hi {B} = B.y.hi
  covers : ((A.m {B}).part (r.R.lo {B}) (r.R.hi {B})).region = Regions.boxSet B
  dummies : ∀ t d, dummy A.P r.R (({B},t),d)
  idle : ∀ v a b, ¬r.U v a b
  start : ∀ v a n, r.X v a n ↔ n = 0 ∧ a.1.1 = {B} ∧
    a.1.2 ∈ Set.Icc (r.R.lo {B}) (r.R.hi {B})
  common : r.D = ∅
  cost : previousSize A = 1

variable {A T : Source B} {N : Layout B} {ι α : Type}

abbrev Windows (m s : ℕ) (α : Type) :=
  Ranges → Scores m → (Tick → Fin m) → Tests m s α

structure Selection [LinearOrder α] (choose : Windows m s α)
    (G : Children.Family A N) (H : Entry → Set ℝ) (J L : Entry × Entry → Set ℝ)
    (old : Record A m s) (out : Record T m s) where
  scores : Scores m
  winner : Tick → Fin m
  lengths : Lengths (change G J old.R out.R) old.U old.X scores winner
  ties : ∀ v a, scores v a = scores (winner a) a → winner a ≤ v
  choice : Deletions.Choice m s α
  insertedPairs : out.U = inserted (change G J old.R out.R) (fresh G H L out.R)
    old.U winner (choose out.R scores winner) choice
  omitted : excludes (fresh G H L out.R) winner out.U
  walks : out.X = admitted (base s) (fresh G H L out.R) scores out.U


structure Progress [DecidableEq ι] (q r : State ι) (G : Children.Family A N)
    (H : Entry → Set ℝ) (J L : Entry × Entry → Set ℝ)
    (old : Record A m s) (out : Record T m s) : Prop where
  bounded : Bounded G H J L old.R out.R
  common : out.P = joined (change G J old.R out.R) old.P (fresh G H L out.R)
  projection : Projects (change G J old.R out.R)
  intervals : out.D.ncard ≤ old.D.ncard + 2 * (links G).ncard +
    (Lax610153.Transport.Live (meetings G H) L).ncard
  count : previousSize T + out.D.ncard ≤ old.D.ncard + 952 * previousSize A + 57248 * T.M.ncard
  retained : ∀ v j, represented A old.R (old.U v) j → j ∉ discarded T →
    represented T out.R (out.U v) j
  finite : ∀ v, (losses A T out.R out.U v).Finite
  loss : s * (∑ v, (losses A T out.R out.U v).ncard) ≤ (2*s + 5*m) * (q.free \ r.free).card
  events : ∀ j ∈ eligible A T, represented T out.R out.P j

end Lax610153.Versions
