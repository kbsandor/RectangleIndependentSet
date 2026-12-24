import Lax610153.Slabs
import Lax610153.SegmentTrees
import Lax610153.Levels

/-!
---
title: The successive whole-frame slab partitions
type: definition
---
Revised TeX lines 806–829 and 966–980. A record keeps its actual
slabs, parameters and exceptions before later changes of coordinates.
The incoming memory contains all earlier slabs in current coordinates
and the immediately preceding component marks. The terminal visit
has its own last-scale task and does not choose another batch of cuts.
-/
namespace Lax610153.Overlay
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Spines Lax610153.Extensions Lax610153.WholeStrips
open Lax610153.StripSchedule Lax610153.SweepCharges Lax610153.Slabs
open Lax610153.SegmentTrees Lax610153.Levels Lax610153.Schedules
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {ι : Type} {m s : ℕ} {S : ι → Segment}

structure Memory where
  earlier : Finset Region
  marks : Finset Point

def emptyMemory : Memory := ⟨∅,∅⟩

def interiorCorners (B : Cell) (H : Finset Region) : Set Point :=
  interior (boxSet B) ∩ ⋃ P ∈ H, Prod.fst '' corners P

structure Stage (ι : Type) (s : ℕ) where
  x : ℝ ≃o ℝ
  y : ℝ ≃o ℝ
  strips : Finset (Index s)
  cuts : Index s → Finset ℝ
  slabs : Index s → Finset Region
  next : Memory
  exceptions : Finset Rod
  free : Finset ι

def shift (D : Stage ι s) (p : Point) : Point := (D.x p.1,D.y p.2)

noncomputable def selected (D : Stage ι s) := cutCount D.strips D.cuts

noncomputable def scaleCost (k : Level S B m s) (X : Sheet m s) (D : Stage ι s) :=
  Q k.book X + (s+1)*(base s)^m * selected D

structure AtScale (F : Finset Segment) (v : Fin m) (G d : ℕ) (H : Memory)
    (k l : Level S B m s) (X Y : Sheet m s) (D : Stage ι s) : Prop where
  index : (D.strips : Set (Index s)) = members X v
  axes : piecewise D.x ∧ piecewise D.y ∧ shift D '' boxSet B = boxSet B
  keep : ∀ e ∈ F, ∀ P ∈ H.earlier,
    points e ⊆ interior P → points e ⊆ interior (shift D '' P)
  stay : ∀ i ∈ members X v, ∀ p ∈ H.marks, p ∈ interior (zone k.A i) →
    shift D p ∈ connectedComponentIn (interior (zone k.A i)) p
  sample : samples l.A Y v D.next.marks
  memory : D.next.earlier = H.earlier.image (fun P => shift D '' P) ∪ D.strips.biUnion D.slabs
  chosen : ∃ M : Finset Point,
    (M : Set Point) = (shift D '' interiorCorners B H.earlier) ∪ D.next.marks ∧
    (∀ p ∈ M, eventAt k.A X v p) ∧ Division k.A X v G M D.cuts D.slabs
  trees : ∀ i ∈ members X v,
    RegionTree (192*((s+1)*(base s)^m)^2) (zone k.A i) (D.slabs i : Set Region)
  losses : Losses S k.q.free d k.book X v D.slabs (scaleCost k X D) D.exceptions D.free
  markCount : G * selected D ≤ (interiorCorners B H.earlier).ncard + 2 * Q l.book Y
  cornerCount : (interiorCorners B D.next.earlier).ncard ≤ (interiorCorners B H.earlier).ncard +
    128*((s+1)*(base s)^m)^2 * (Q k.book X + selected D)

inductive Partitions (F : Finset Segment) (v : Fin m) (G : ℕ) :
    Memory → List (Level S B m s × Sheet m s) → List ℕ → List (Stage ι s) → Prop
  | last {H} {k : Level S B m s} {X d} (terminal : limits S k.q.free k.A d) :
      Partitions F v G H [(k,X)] [d] []
  | more {H} {k l : Level S B m s} {X Y d ds D tail rest}
      (here : AtScale F v G d H k l X Y D)
      (later : Partitions F v G D.next ((l,Y)::tail) ds rest) :
      Partitions F v G H ((k,X)::(l,Y)::tail) (d::ds) (D::rest)

end Lax610153.Overlay
