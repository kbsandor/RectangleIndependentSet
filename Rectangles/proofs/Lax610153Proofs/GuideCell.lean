import Lax610153.Guides
import Lax610153Proofs.CellLinked
import Lax610153Proofs.MakeGuide
import Lax610153Proofs.ReachLinks

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Shells
open Lax610153.Guides Lax610153.LinkChains

/-- Relative to a mosaic on the same grid, a cell lies entirely in
the mosaic or misses its open interior, even at grid vertices. -/
theorem square_or_free {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    boxSet (square f g p) ⊆ mosaic f g W ∨
      Disjoint (boxSet (square f g p)) (interior (mosaic f g W)) := by
  by_cases member : p ∈ W
  · exact Or.inl (fun x hx => Set.mem_iUnion₂.mpr ⟨p, member, hx⟩)
  · exact Or.inr (Set.disjoint_left.mpr fun x onCell inside =>
      member (incident_occupied hf hg inside onCell))

/-- Prescribed points of an occupied cell have nearby guide colors.
Inside a current shell the targets can use its perimeter. In a free
cell the two approaches and a two-link connector use at most ten links. -/
theorem guide_cell {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} {y : Point → Point} {c : Point → Color}
    (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (guide : Guide P V X Q y)
    (short : shortRoutes P X Q c) {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (grid : ∀ i ∈ X, ∃ W, mosaic f g W = boxSet (Q i)) {p : Site}
    (cell : boxSet (square f g p) ⊆ P) {u v : Point}
    (hu : u ∈ boxSet (square f g p) ∩ marked P V Q)
    (hv : v ∈ boxSet (square f g p) ∩ marked P V Q) :
    near (c (y u)) (c (y v)) := by
  have uBoundary : y u ∈ frontier P := guide.target u ⟨cell hu.1, hu.2⟩
  have vBoundary : y v ∈ frontier P := guide.target v ⟨cell hv.1, hv.2⟩
  by_cases shell : ∃ i ∈ X, boxSet (square f g p) ⊆ boxSet (Q i)
  · obtain ⟨i, hi, within⟩ := shell
    have uShell : y u ∈ boxSet (Q i) := guide.shell i hi u ⟨within hu.1, hu.2⟩
    have vShell : y v ∈ boxSet (Q i) := guide.shell i hi v ⟨within hv.1, hv.2⟩
    have path := perimeter_free h reg sub fit hi
      (show y u ∈ boxSet (Q i) ∩ frontier P from ⟨uShell, uBoundary⟩)
      (show y v ∈ boxSet (Q i) ∩ frontier P from ⟨vShell, vBoundary⟩)
    exact short _ uBoundary _ vBoundary (reaches_mono path (by decide))
  · have freeCell : boxSet (square f g p) ⊆ freePart P X Q := by
      intro x hx
      refine ⟨cell hx, ?_⟩
      intro inShell
      obtain ⟨i, hi, inner⟩ := Set.mem_iUnion₂.mp inShell
      obtain ⟨W, eq⟩ := grid i hi
      rcases square_or_free hf hg W p with included | avoids
      · exact shell ⟨i, hi, eq ▸ included⟩
      · exact Set.disjoint_left.mp avoids hx (eq.symm ▸ inner)
    have uLeg := guide.approach u ⟨freeCell hu.1, hu.2⟩
    have vLeg := guide.approach v ⟨freeCell hv.1, hv.2⟩
    have connect := reaches_box freeCell hu.1 hv.1
    exact short _ uBoundary _ vBoundary
      (reaches_trans (reaches_trans (reaches_symm uLeg) connect) vLeg)

end Lax610153Proofs
