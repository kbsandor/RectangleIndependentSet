import Lax610153.GroupSweep
import Lax610153Proofs.GroupTerminalAxes
import Lax610153Proofs.MarkerBoxes
import Lax610153Proofs.MarkEvents
import Lax610153Proofs.CorrectedIsolation

/-!
# Loss-free terminal isolation for concatenated group sweeps
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees

/-- Terminal isolation for a clipped group. The original sweep cuts supply
the finite order of markers. Corrections in disjoint neighborhoods preserve
that order and keep all segments. -/
theorem group_terminal {ι : Type} {S : ι → Segment} {V : Finset ι}
    {B : Box ℝ} {P Z : Region} {k d : ℕ}
    (sweep : Swept S V k d Z) (sub : P ⊆ Z) (reg : IsRegion P)
    (input : Free S V B) (inside : ∀ i ∈ V, points (S i) ⊆ interior P) :
    isolates S V P (192*(sides P + 2*(2*(sides P+k)^2 + 8*(k*d + 8*(k+1)^2))^2 + 1)^2) := by
  classical
  obtain ⟨U, shape, comparable, ⟨lines, count, event⟩, charge⟩ := sweep.sweep
  obtain ⟨H, ok, hx, hy⟩ := marker_boxes input inside
  have eventFor (a : ι) (ha : a ∈ V) :
      ∃ Q ∈ U, (boxSet (H a) ∩ frontier Q).Nonempty := by
    obtain ⟨p, hp, goodX, goodY⟩ :=
      generic_open_point isOpen_interior (box_open_nonempty (ok a ha).1) count
    have inH := interior_subset hp
    have inZ := interior_mono sub ((ok a ha).2.1 inH)
    obtain ⟨Q, hQ, atQ⟩ := event p inZ goodX goodY
    exact ⟨Q, hQ, p, inH, atQ⟩
  choose! Q hQ atEvent using eventFor
  obtain ⟨T, mem, nested, separate, status⟩ :=
    order_events V Q (fun a ha b hb => comparable (Q a) (hQ a ha) (Q b) (hQ b hb))
  let R (a : ι) := closure (interior (P ∩ Q a))
  have mono {a b : ι} (earlier : Q a ⊆ Q b) : R a ⊆ R b :=
    closure_mono (interior_mono (Set.inter_subset_inter_right _ earlier))
  have inc (a : ι) (ha : a ∈ V) : R a ⊆ P ∩ Q a :=
    closure_minimal interior_subset ((region_isClosed reg).inter
      (region_isClosed (shape (Q a) (hQ a ha)).1))
  refine isolation_from_order input reg inside R T
    (u := 2*(sides P+k)^2) (e := k*d + 8*(k+1)^2) ?_ mem ?_ separate ?_
  · intro a ha
    obtain ⟨regQ, _, qCount⟩ := shape (Q a) (hQ a ha)
    exact ⟨clip_region reg regQ, (inc a ha).trans Set.inter_subset_left,
      (clip_sides reg regQ).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add_left qCount _) 2))⟩
  · intro a ha b hb
    exact (nested a ha b hb).imp (fun h => ⟨h.1, mono h.2⟩) (fun h => ⟨h.1, mono h.2⟩)
  intro a ha
  obtain ⟨regQ, _, qCount⟩ := shape (Q a) (hQ a ha)
  obtain ⟨J, jCount, clean⟩ := charge (Q a) (hQ a ha)
  obtain ⟨E, eCount, clear⟩ := marker_frontier_sides V H hx hy regQ
  have eBound : E.card ≤ 8*(k+1)^2 := by
    apply (eCount.trans (Nat.mul_le_mul_left 2 qCount)).trans
    nlinarith
  refine ⟨J ∪ E, (Finset.card_union_le J E).trans (Nat.add_le_add jCount eBound), ?_⟩
  intro b hb out
  obtain ⟨p, inH, atQ⟩ := atEvent b hb
  obtain ⟨yes, no⟩ := marker_decision (region_isClosed (shape (Q b) (hQ b hb)).1)
    (ok b hb).2.2 inH atQ (status a ha b hb)
    (clear b hb (fun hit => out (Finset.mem_union_right _ hit)))
    (clean b hb (fun hit => out (Finset.mem_union_left _ hit)))
  refine ⟨?_, fun after => (no after).mono_right ((inc a ha).trans Set.inter_subset_right)⟩
  intro before
  change points (S b) ⊆ interior (closure (interior (P ∩ Q a)))
  rw [clip_interior reg regQ]
  exact Set.subset_inter (inside b hb) (yes before)

end Lax610153Proofs
