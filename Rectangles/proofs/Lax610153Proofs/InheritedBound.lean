import Lax610153.Intervals
import Lax610153Proofs.DoubleOverlay
import Lax610153Proofs.GeometricTransfer

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Subdivision Lax610153.TimeRanges
open Lax610153.Transfer Lax610153.Refinement Lax610153.Intervals

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J : Entry × Entry → Set ℝ}
variable {D : Set Arc} {R' : Ranges} {P : Lax610153.Walks.System}

/-- Count the inherited arcs by intersecting each old physical span
with a transfer interval from each of its endpoint entries. -/
theorem inherited_bound (table : Presentation A R' P D) (tr : Transfers G H J)
    (apart : ∀ z ∈ links G, ∀ y ∈ links G, z.1.2 = y.1.2 →
      (physical z.1).2 = (physical y.1).2 → z ≠ y → Disjoint (J z) (J y)) :
    (inherited G J D).Finite ∧ (inherited G J D).ncard ≤ D.ncard + 2 * (links G).ncard := by
  have finite : (triples G J D).Finite :=
    ((table.finite.prod tr.finite).prod tr.finite).subset fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hz.2.2.1⟩
  have linkRange (z : Entry × Entry) (hz : z ∈ links G) : interval (J z) := by
    obtain ⟨hull, nonempty, _⟩ := tr.intervals z hz
    obtain ⟨l, _, r, _, le, eq⟩ := hull.2.resolve_left nonempty.ne_empty
    exact ⟨l, r, le, eq⟩
  have onPos (e i : Arc) (he : e ∈ D) (hi : i ∈ D) (eq : e.pos = i.pos) (ne : e ≠ i) :
      Disjoint e.span i.span := table.apart e he i hi (congrArg Prod.snd eq) ne
  have onNeg (e i : Arc) (he : e ∈ D) (hi : i ∈ D) (eq : e.neg = i.neg) (ne : e ≠ i) :
      Disjoint e.span i.span := by
    have same := (table.valid e he).axis.trans ((congrArg Prod.snd eq).trans (table.valid i hi).axis.symm)
    exact table.apart e he i hi same ne
  have linkApart (z y : Entry × Entry) (hz : z ∈ links G) (hy : y ∈ links G)
      (eq : z.1 = y.1) (ne : z ≠ y) : Disjoint (J z) (J y) :=
    apart z hz y hy (congrArg Prod.snd eq) (congrArg (fun v : Entry => (physical v).2) eq) ne
  have count : (triples G J D).ncard ≤ D.ncard + 2 * (links G).ncard :=
    double_closed table.finite tr.finite Arc.span J Arc.pos Arc.neg Prod.fst
      (fun e he => (table.valid e he).closed) linkRange onPos onNeg linkApart
  exact ⟨finite.image _, (Set.ncard_image_le finite).trans count⟩

end Lax610153Proofs
