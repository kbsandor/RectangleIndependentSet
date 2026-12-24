import Lax610153.Subdivision
import Lax610153Proofs.RunGaps
import Lax610153Proofs.GapCells
import Lax610153Proofs.PartEvents
import Lax610153Proofs.MotionParts

namespace Lax610153Proofs
open Lax610153.Slices Lax610153.Subdivision

/-- Cut at gaps between runs on each port and isolate the selected events.
The extreme times can be enlarged to cover the whole motion. -/
theorem time_mesh {α β : Type} {S : Set α} (fin : S.Finite) (port : α → β) (H : α → Set ℝ)
    (interval : ∀ i ∈ S, ∃ a b, a ≤ b ∧ H i = Set.Icc a b)
    (dis : ∀ i ∈ S, ∀ j ∈ S, port i = port j → i ≠ j → Disjoint (H i) (H j))
    {X E : Set ℝ} (xf : X.Finite) (ef : E.Finite) (sub : X ⊆ E) {m : Motion} (h : m.valid) :
    ∃ I : Set Slot, I.Finite ∧ I.ncard ≤ S.ncard + 2 * X.ncard + 1 ∧
      (∀ z ∈ I, z.1 < z.2) ∧
      (∀ z ∈ I, ∀ w ∈ I, z ≠ w → z.2 ≤ w.1 ∨ w.2 ≤ z.1) ∧
      (⋃ z ∈ I, (m.part z.1 z.2).region) = m.region ∧
      (∀ t ∈ E, ∃ z ∈ I, t ∈ Set.Ioo z.1 z.2) ∧
      (∀ z ∈ I, ∀ i ∈ S, ∀ j ∈ S, port i = port j →
        (H i ∩ Set.Ioo z.1 z.2).Nonempty → (H j ∩ Set.Ioo z.1 z.2).Nonempty → i = j) ∧
      ∀ z ∈ I, ∀ x ∈ X, x ∈ Set.Ioo z.1 z.2 → ∀ t ∈ E, t ∈ Set.Ioo z.1 z.2 → x = t := by
  obtain ⟨G, finiteG, countG, avoidE, betweenRuns, betweenEvents⟩ :=
    run_gaps fin port H interval dis xf ef sub
  obtain ⟨a₀, low⟩ := (ef.union finiteG).bddBelow
  obtain ⟨b₀, high⟩ := (ef.union finiteG).bddAbove
  obtain ⟨a, b, aa₀, b₀b, ab, whole⟩ := part_extremes h a₀ b₀
  have room : E ∪ G ⊆ Set.Ioo a b :=
    fun _ ht => ⟨aa₀.trans_le (low ht), (high ht).trans_lt b₀b⟩
  obtain ⟨I, finiteI, countI, valid, separate, cover, telescope⟩ :=
    gap_cells ab finiteG (fun _ hg => room (Or.inr hg))
  refine ⟨I, finiteI, by omega, fun z hz => (valid z hz).2.1, separate, ?_, ?_, ?_, ?_⟩
  · have joined := telescope (fun s t => (m.part s t).region)
      (fun _ _ _ _ first second _ => part_join h first second)
    simpa only [whole] using joined
  · intro t ht
    have inside := room (Or.inl ht)
    have noGap := fun hg => Set.disjoint_left.mp avoidE hg ht
    obtain ⟨z, hz, htZ⟩ := cover t ⟨inside.1.le, inside.2.le⟩
    obtain ⟨_, _, _, left, right, _⟩ := valid z hz
    have lower : z.1 < t := lt_of_le_of_ne htZ.1 fun eq => by
      rcases Set.mem_insert_iff.mp left with endpoint | hg
      · exact inside.1.ne (endpoint.symm.trans eq)
      · exact noGap (eq ▸ hg)
    have upper : t < z.2 := lt_of_le_of_ne htZ.2 fun eq => by
      rcases Set.mem_insert_iff.mp right with endpoint | hg
      · exact inside.2.ne (eq.trans endpoint)
      · exact noGap (eq.symm ▸ hg)
    exact ⟨z, hz, lower, upper⟩
  · intro z hz i hi j hj key first second
    obtain ⟨s, hs, hsZ⟩ := first
    obtain ⟨t, ht, htZ⟩ := second
    by_contra ne
    have diff : s ≠ t := fun eq => Set.disjoint_left.mp (dis i hi j hj key ne) hs (eq.symm ▸ ht)
    have noGap : Disjoint (Set.Ioo z.1 z.2) G := (valid z hz).2.2.2.2.2
    rcases diff.lt_or_gt with st | ts
    · obtain ⟨g, hg, sg, gt⟩ := betweenRuns i hi j hj key ne s hs t ht st
      exact Set.disjoint_left.mp noGap ⟨hsZ.1.trans sg, gt.trans htZ.2⟩ hg
    · obtain ⟨g, hg, tg, gs⟩ := betweenRuns j hj i hi key.symm (Ne.symm ne) t ht s hs ts
      exact Set.disjoint_left.mp noGap ⟨htZ.1.trans tg, gs.trans hsZ.2⟩ hg
  · intro z hz x hx hxZ t ht htZ
    by_contra ne
    obtain ⟨g, hg, between⟩ := betweenEvents x hx t ht ne
    have noGap : Disjoint (Set.Ioo z.1 z.2) G := (valid z hz).2.2.2.2.2
    exact Set.disjoint_left.mp noGap
      ⟨(lt_min hxZ.1 htZ.1).trans between.1, between.2.trans (max_lt hxZ.2 htZ.2)⟩ hg

end Lax610153Proofs
