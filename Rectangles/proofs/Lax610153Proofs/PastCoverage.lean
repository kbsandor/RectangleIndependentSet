import Lax610153.Subdivision
import Lax610153Proofs.PastTooth

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Extensions
open Lax610153.Groups Lax610153.Mixed Lax610153.Atlas Lax610153.Arms
open Lax610153.Panels Lax610153.PanelLemma Lax610153.Fragments Lax610153.Sweeps
open Lax610153.Subdivision

private theorem from_old_mark {B : Cell} {A : Source B} {N : Layout B} {K C : Set Cell} {s : Slot}
    {i : Rod} (marks : A.M ⊆ N.M) (hk : K ∈ N.U) (p : fromPort A N K s i C) :
    i ∈ A.M := by
  obtain ⟨ip, hc, w, _, lab, u, ⟨hu, unmarked, x, bx, supported⟩, tip⟩ := p
  obtain ⟨j, hj, labj, _, _⟩ := A.bases u hu unmarked x bx C hc supported
  have jm := (A.portData C hc j hj).1
  have im := (N.til.portData K hk i ip).1
  have sameTipLabel : u.tip.rod.label = w.tip.rod.label :=
    congrArg (fun t : Tip => t.rod.label) tip
  have same : j = i := N.plan.spines.labels (marks jm) im
    (labj.trans (sameTipLabel.trans lab.symm))
  exact same ▸ jm

/-- When a subdivision cell has two old port sources, every held arm
has an earlier supported stroke in its corresponding source panel. -/
theorem both_old {ι : Type} {S : ι → Segment} {q q' : State ι} {B : Cell}
    {A : Source B} {N : Layout B} {K C Q : Set Cell} {s : Slot} {I : Set Slot} {i j : Rod}
    (h : Recorded S B q A.D) (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (teeth : Rod.bar '' (N.D \ N.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (q'.free : Set ι)))
    (hk : K ∈ N.U) (pi : Partition A N K I) (hs : s ∈ I)
    (p : fromPort A N K s i C) (r : fromPort A N K s j Q) (diff : i ≠ j) :
    ∀ w ∈ holds N K s,
      (i.label = w.tip.rod.label ∧ past A C w) ∨ (j.label = w.tip.rod.label ∧ past A Q w) := by
  have im := from_old_mark marks hk p
  have jm := from_old_mark marks hk r
  have labels : i.label ≠ j.label := fun eq => diff (N.plan.spines.labels (marks im) (marks jm) eq)
  obtain ⟨finitePorts, countedPorts⟩ := N.til.portCount K hk
  have ports : ({i, j} : Set Rod) = N.P K := by
    apply Set.eq_of_subset_of_ncard_le
      (Set.insert_subset p.1 (Set.singleton_subset_iff.mpr r.1)) _ finitePorts
    rw [Set.ncard_pair diff]
    exact countedPorts
  intro w hw
  obtain ⟨newStroke, newTooth, x, base, support⟩ := hw.1
  obtain ⟨k, kp, lab, _, _⟩ := N.til.bases w newStroke newTooth x base K hk support
  have portCases : k = i ∨ k = j := by
    rw [← ports] at kp
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using kp
  have km : k ∈ A.M := by
    rcases portCases with rfl | rfl
    · exact im
    · exact jm
  obtain ⟨oldTooth, _, u, hu, tip⟩ :=
    past_tooth h A.plan N.plan keep marks teeth newStroke newTooth base km lab
  have known : ∃ Z ∈ A.U, past A Z w := by
    by_contra noSource
    have missedOld : u ∈ missed A.M A.E A.U := by
      refine ⟨hu, by simpa only [tip] using oldTooth, ?_⟩
      rintro ⟨y, by', Z, hz, supported⟩
      exact noSource ⟨Z, hz, u, ⟨hu, by simpa only [tip] using oldTooth, y, by', supported⟩, tip⟩
    have missedNew : oldMiss A N w := ⟨newStroke, u, missedOld, tip⟩
    obtain ⟨v, hv, labelV, _⟩ := p.2.2
    obtain ⟨v', hv', labelV', _⟩ := r.2.2
    have eq := pi.isolate s hs w hw missedNew v hv
    have eq' := pi.isolate s hs w hw missedNew v' hv'
    rw [← eq] at labelV
    rw [← eq'] at labelV'
    exact labels (labelV.trans labelV'.symm)
  obtain ⟨Z, hz, prior⟩ := known
  have source : fromPort A N K s k Z := ⟨kp, hz, w, hw, lab, prior⟩
  rcases portCases with eq | eq
  · subst k
    have same := pi.single s hs i Z C source p
    exact Or.inl ⟨lab, same ▸ prior⟩
  · subst k
    have same := pi.single s hs j Z Q source r
    exact Or.inr ⟨lab, same ▸ prior⟩

end Lax610153Proofs
