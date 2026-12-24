import Lax610153.Refinement
import Lax610153Proofs.ClosedOverlay
import Lax610153Proofs.ChildBanks

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Groups Lax610153.Transfer Lax610153.Subdivision Lax610153.Refinement

/-- Meetings of child port intervals across a new spine are bounded by
the closed interval overlay on its two banks. -/
theorem meeting_bounds {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} (h : BaseIntervals G H) :
    (meetings G H).Finite ∧ (meetings G H).ncard ≤ 4 * G.U.ncard := by
  obtain ⟨finite, count⟩ := child_entries G
  let posEntries : Set Entry := {z ∈ entries G.U G.ports | (physical z).2 = true}
  let negEntries : Set Entry := {z ∈ entries G.U G.ports | (physical z).2 = false}
  have subPos : posEntries ⊆ entries G.U G.ports := fun _ hz => hz.1
  have subNeg : negEntries ⊆ entries G.U G.ports := fun _ hz => hz.1
  have finitePos := finite.subset subPos
  have finiteNeg := finite.subset subNeg
  let overlaps : Set (Entry × Entry) :=
    {z | z.1 ∈ posEntries ∧ z.2 ∈ negEntries ∧ z.1.2 = z.2.2 ∧ (H z.1 ∩ H z.2).Nonempty}
  have included : meetings G H ⊆ overlaps := by
    rintro z ⟨hz, hw, same, _, pos, neg, common⟩
    exact ⟨⟨hz, pos⟩, ⟨hw, neg⟩, same, common⟩
  have finiteOverlaps : overlaps.Finite := (finitePos.prod finiteNeg).subset
    fun _ hz => ⟨hz.1, hz.2.1⟩
  have intervals (z : Entry) (hz : z ∈ entries G.U G.ports) :
      ∃ l r, l ≤ r ∧ H z = Set.Icc l r := by
    obtain ⟨hull, nonempty, _⟩ := h.bounds z hz
    obtain ⟨l, _, r, _, le, eq⟩ := hull.2.resolve_left nonempty.ne_empty
    exact ⟨l, r, le, eq⟩
  have counted : overlaps.ncard ≤ posEntries.ncard + negEntries.ncard :=
    keyed_closed finitePos finiteNeg H H Prod.snd Prod.snd
      (fun z hz => intervals z hz.1) (fun z hz => intervals z hz.1)
      (fun z y hz hy eq ne => h.disjoint z hz.1 y hy.1 (Prod.ext eq (hz.2.trans hy.2.symm)) ne)
      (fun z y hz hy eq ne => h.disjoint z hz.1 y hy.1 (Prod.ext eq (hz.2.trans hy.2.symm)) ne)
  refine ⟨finiteOverlaps.subset included, (Set.ncard_le_ncard included finiteOverlaps).trans
    (counted.trans ?_)⟩
  have posCount := Set.ncard_le_ncard subPos finite
  have negCount := Set.ncard_le_ncard subNeg finite
  omega

/-- Two different meetings on the same spine have disjoint overlaps. -/
theorem meetings_disjoint {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} (h : BaseIntervals G H) {z y : Entry × Entry}
    (hz : z ∈ meetings G H) (hy : y ∈ meetings G H) (eq : z.1.2 = y.1.2) (ne : z ≠ y) :
    Disjoint (H z.1 ∩ H z.2) (H y.1 ∩ H y.2) := by
  obtain ⟨zPos, zNeg, zRod, _, zTrue, zFalse, _⟩ := hz
  obtain ⟨yPos, yNeg, yRod, _, yTrue, yFalse, _⟩ := hy
  by_cases pos : z.1 = y.1
  · have neg : z.2 ≠ y.2 := fun same => ne (Prod.ext pos same)
    have key : physical z.2 = physical y.2 :=
      Prod.ext (zRod.symm.trans (eq.trans yRod)) (zFalse.trans yFalse.symm)
    exact (h.disjoint z.2 zNeg y.2 yNeg key neg).mono Set.inter_subset_right Set.inter_subset_right
  · have key : physical z.1 = physical y.1 := Prod.ext eq (zTrue.trans yTrue.symm)
    exact (h.disjoint z.1 zPos y.1 yPos key pos).mono Set.inter_subset_left Set.inter_subset_left

end Lax610153Proofs
