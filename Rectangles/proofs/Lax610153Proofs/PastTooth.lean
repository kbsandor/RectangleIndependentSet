import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Groups Lax610153.Mixed Lax610153.Atlas Lax610153.Arms

/-- An arm on a retained spine was already a tooth, with the same base
and tip, in the earlier drawing. -/
theorem past_tooth {ι : Type} {S : ι → Segment} {q q' : State ι} {B : Cell}
    {D D' M M' : Set Rod} {E E' : Set Stroke} {F F' : Finset Cell} {L L' : Cell → Labels}
    {w : Stroke} {x : ℝ} {i : Rod} (h : Recorded S B q D) (c : Plan B D M E F L)
    (n : Plan B D' M' E' F' L') (keep : D ⊆ D') (marks : M ⊆ M')
    (teeth : Rod.bar '' (D' \ M') =
      Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (q'.free : Set ι)))
    (hw : w ∈ E') (iw : w.tip.rod ∉ M') (bx : AtBase M' w.tip.rod x)
    (hi : i ∈ M) (lab : i.label = w.tip.rod.label) :
    w.tip.rod ∉ M ∧ AtBase M w.tip.rod x ∧ ∃ u ∈ E, u.tip = w.tip := by
  obtain ⟨onTooth, j, hj, labj, onSpine⟩ := bx
  have eqSpine : j = i := n.spines.labels hj (marks hi) (labj.symm.trans lab.symm)
  subst j
  have newRod := in_plan n hw
  have source : w.tip.rod.bar ∈ Rod.bar '' (D' \ M') :=
    Set.mem_image_of_mem _ ⟨newRod, iw⟩
  rw [teeth] at source
  have oldRod : w.tip.rod ∈ D := by
    rcases source with ⟨j, hj, eq⟩ | ⟨t, ht, eq⟩
    · have eqRod : j = w.tip.rod := by
        by_contra ne
        have sep := n.diagram.generic j (keep hj.1) w.tip.rod newRod ne
        exact no_parallel sep (congrArg Segment.vertical eq) 0 0
          (congrArg (fun s : Segment => along s 0) eq)
      exact eqRod ▸ hj.1
    · have hitFree : along w.tip.rod.bar x ∈ points (S t) := by
        rw [eq]
        exact onTooth
      have hitOld : along w.tip.rod.bar x ∈ q.combs := by
        rw [← h.exactUnion]
        exact Set.mem_iUnion₂.mpr ⟨i, c.spines.sub hi, onSpine⟩
      exact (Set.disjoint_left.mp (h.valid.away t ht.1) hitFree hitOld).elim
  have tip : w.tip ∈ Stroke.tip '' E := by
    rw [c.done.2]
    exact oldRod
  exact ⟨fun hm => iw (marks hm), ⟨onTooth, i, hi, lab.symm, onSpine⟩, tip⟩

end Lax610153Proofs
