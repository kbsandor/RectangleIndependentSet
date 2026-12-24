import Lax610153.Refinement
import Lax610153Proofs.BoundedCopies
import Lax610153Proofs.FitCuts

/-!
# Bounded time intervals and two copy indices for source and child panels
-/

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Regions Lax610153.Sectors Lax610153.Groups
open Lax610153.Extensions
open Lax610153.Ports Lax610153.Shapes Lax610153.Sweeps Lax610153.Pieces
open Lax610153.Slices Lax610153.Subdivision Lax610153.Children

private theorem motion_tails {m : Motion} (h : m.valid) :
    ∃ lo hi : ℝ, (∀ t ≤ lo, m.cutAt t = ∅) ∧ (∀ t ≥ hi, m.cutAt t = ∅) := by
  cases m with
  | flat v l r b t =>
    refine ⟨b, t, ?_, ?_⟩
    · intro x hx
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => hx.not_gt h.2.2.1
    · intro x hx
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ h => hx.not_gt h.2.2.2
  | bent o a l r f =>
    obtain ⟨mono, bounds, b, t, _, atLower, atUpper⟩ := window_properties h.1 f
    refine ⟨b, t, ?_, ?_⟩
    · intro x hx
      have fixed : window l r f x = l :=
        le_antisymm ((mono hx).trans atLower.le) (bounds x).1
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hz
      change chart o a p ∈ cut l r (window l r f x) at hz
      rw [fixed] at hz
      obtain ⟨_, _, _, _, growth⟩ := (open_band h.1 ⟨h.2.1.le, h.2.2.1.le⟩).mp hz.1
      rcases hz.2 with hx | hy
      · exact growth.elim (fun more => more.not_ge hx.1.le) (fun more => more.not_ge hx.2.2)
      · exact growth.elim (fun more => more.not_ge hy.2.2) (fun more => more.not_ge hy.1.le)
    · intro x hx
      have fixed : window l r f x = r :=
        le_antisymm (bounds x).2 (atUpper.ge.trans (mono hx))
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hz
      change chart o a p ∈ cut l r (window l r f x) at hz
      rw [fixed] at hz
      obtain ⟨_, _, xlt, ylt⟩ := band_inside hz.1
      rcases hz.2 with hx | hy
      · exact xlt.ne hx.1
      · exact ylt.ne hy.1

private theorem motion_bounds {m : Motion} {W : Set Stroke} {J : Set Rod} (S : Rod → Set ℝ)
    (valid : m.valid) (finiteArms : W.Finite) (finitePorts : J.Finite) (cardPorts : J.ncard ≤ 2)
    (compactPort : ∀ i ∈ J, IsCompact (S i)) :
    ∃ a b : ℝ, a < b ∧
      (∀ w ∈ W, m.time w ∈ Set.Ioo a b) ∧
      (∀ i ∈ J, ∀ x ∈ S i, m.readPort i x ∈ Set.Ioo a b) ∧
      (∀ t ∉ Set.Ioo a b, m.cutAt t = ∅) ∧ Nonempty (↥J ↪ Bool) := by
  classical
  let eventTimes := m.time '' W
  let portTimes := ⋃ i ∈ J, m.readPort i '' S i
  have compactEvents : IsCompact eventTimes := (finiteArms.image m.time).isCompact
  have compactPorts : IsCompact portTimes := finitePorts.isCompact_biUnion fun i hi =>
    (compactPort i hi).image (motion_port valid i).cont
  have compact := compactEvents.union compactPorts
  obtain ⟨lo, low⟩ := compact.bddBelow
  obtain ⟨hi, high⟩ := compact.bddAbove
  obtain ⟨cl, cr, lower, upper⟩ := motion_tails valid
  let a := min lo (min cl 0) - 1
  let b := max hi (max cr 0) + 1
  have aBase : a < 0 := by
    dsimp [a]
    linarith [(min_le_right lo (min cl 0)).trans (min_le_right cl 0)]
  have bBase : 0 < b := by
    dsimp [b]
    linarith [(le_max_right cr 0).trans (le_max_right hi (max cr 0))]
  have aLow : a < lo := by
    dsimp [a]
    linarith [min_le_left lo (min cl 0)]
  have bHigh : hi < b := by
    dsimp [b]
    linarith [le_max_left hi (max cr 0)]
  have inside {x : ℝ} (hx : x ∈ eventTimes ∪ portTimes) : x ∈ Set.Ioo a b :=
    ⟨aLow.trans_le (low hx), (high hx).trans_lt bHigh⟩
  refine ⟨a, b, aBase.trans bBase, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact inside (Or.inl (Set.mem_image_of_mem _ hw))
  · intro i hi x hx
    exact inside (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_image_of_mem _ hx⟩))
  · intro t ht
    by_cases h : t ≤ a
    · apply lower t (h.trans _)
      dsimp [a]
      linarith [(min_le_right lo (min cl 0)).trans (min_le_left cl 0)]
    · have b_le_t : b ≤ t := le_of_not_gt (fun hb => ht ⟨lt_of_not_ge h, hb⟩)
      have cr_le_b : cr ≤ b := by
        dsimp [b]
        linarith [(le_max_left cr 0).trans (le_max_right hi (max cr 0))]
      exact upper t (cr_le_b.trans b_le_t)
  · let := finitePorts.fintype
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_bool]
    exact cardPorts

theorem child_bounds {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {C : Set Cell} (hc : C ∈ G.U) :
    ∃ a b : ℝ, a < b ∧
      (∀ w ∈ (G.part C).arms, (G.part C).m.time w ∈ Set.Ioo a b) ∧
      (∀ i ∈ G.ports C, ∀ x ∈ port (G.host C) i, G.clockAt (C, i) x ∈ Set.Ioo a b) ∧
      (∀ t ∉ Set.Ioo a b, (G.part C).m.cutAt t = ∅) ∧ Nonempty (↥(G.ports C) ↪ Bool) := by
  have host := G.parent C hc
  have ready := G.ready C hc
  obtain ⟨hostFin, hostCount⟩ := N.til.portCount (G.host C) host
  have portsSub : G.ports C ⊆ N.P (G.host C) := fun _ hi => hi.1
  have finitePorts := hostFin.subset portsSub
  have cardPorts := (Set.ncard_le_ncard portsSub hostFin).trans hostCount
  have finiteArms := (drawn_info N.plan.done.1).1.subset
    (show (G.part C).arms ⊆ N.E from fun _ hw => (ready.assigned hw).1.1)
  apply motion_bounds (port (G.host C)) ready.valid finiteArms finitePorts cardPorts
  intro i hi
  obtain ⟨_, ⟨l, r, _, eq⟩, _⟩ := N.til.portData (G.host C) host i (portsSub hi)
  rw [eq]
  exact isCompact_Icc

theorem source_bounds {B : Cell} {A : Source B} {C : Set Cell} (hc : C ∈ A.U) :
    ∃ a b : ℝ, a < b ∧
      (∀ w ∈ carried A.M A.E C, (A.m C).time w ∈ Set.Ioo a b) ∧
      (∀ i ∈ A.P C, ∀ x ∈ port C i, priorReading A (C, i) x ∈ Set.Ioo a b) ∧
      (∀ t ∉ Set.Ioo a b, (A.m C).cutAt t = ∅) ∧ Nonempty (↥(A.P C) ↪ Bool) := by
  obtain ⟨finitePorts, cardPorts⟩ := A.portCount C hc
  have finiteArms := (drawn_info A.plan.done.1).1.subset
    (show carried A.M A.E C ⊆ A.E from fun _ hw => hw.1)
  apply motion_bounds (port C) (A.valid C hc) finiteArms finitePorts cardPorts
  intro i hi
  obtain ⟨_, l, r, _, eq⟩ := A.portData C hc i hi
  rw [eq]
  exact isCompact_Icc

end Lax610153Proofs
