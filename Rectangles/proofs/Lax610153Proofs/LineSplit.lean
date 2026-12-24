import Lax610153Proofs.PairingTheorem

/-!
# Splitting a segment at the interior interval of a region
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines

private def subsegment (s : Segment) (l r : ℝ) (h : l < r) : Segment :=
  ⟨s.vertical, l, r, s.level, h⟩

private theorem inside_segment {s : Segment} {l r : ℝ} (h : l < r)
    (hl : s.lo ≤ l) (hr : r ≤ s.hi) :
    points (subsegment s l r h) ⊆ points s := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := on_rod hp
  exact along_mem.mpr ⟨hl.trans hx.1, hx.2.trans hr⟩

private noncomputable def optional_segment (s : Segment) (l r : ℝ) : Finset Segment :=
  if h : l < r then {subsegment s l r h} else ∅

private theorem optional_card (s : Segment) (l r : ℝ) : (optional_segment s l r).card ≤ 1 := by
  by_cases h : l < r <;> simp [optional_segment, h]

private theorem mem_optional {s t : Segment} {l r : ℝ} (h : t ∈ optional_segment s l r) :
    ∃ lt : l < r, t = subsegment s l r lt := by
  by_cases lt : l < r
  · exact ⟨lt, by simpa [optional_segment, lt] using h⟩
  · simp [optional_segment, lt] at h

private theorem in_optional (s : Segment) {l r : ℝ} (lt : l < r) :
    subsegment s l r lt ∈ optional_segment s l r := by
  simp [optional_segment, lt]

theorem line_split (s : Segment) (P : Region) (sub : points s ⊆ P)
    (con : {x : ℝ | along s x ∈ interior P}.OrdConnected) :
    ∃ G : Finset Segment, G.card ≤ 3 ∧
      (∀ p ∈ points s, ∃ t ∈ G, p ∈ points t) ∧
      (∀ t ∈ G, points t ⊆ points s ∧
        ((∀ x ∈ Set.Ioo t.lo t.hi, along t x ∈ interior P) ∨ points t ⊆ frontier P)) := by
  classical
  let I : Set ℝ := {x | along s x ∈ interior P}
  let X := Set.Icc s.lo s.hi ∩ I
  by_cases nonempty : X.Nonempty
  swap
  · refine ⟨{s}, by simp, fun p hp => ⟨s, Finset.mem_singleton_self _, hp⟩, ?_⟩
    intro t ht
    have eq := Finset.mem_singleton.mp ht
    subst t
    refine ⟨Set.Subset.rfl, Or.inr ?_⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := on_rod hp
    exact ⟨subset_closure (sub hp), fun inside => nonempty ⟨x, hx, inside⟩⟩
  have cont : Continuous (along s) := by
    change Continuous fun x => along s x
    cases v : s.vertical
    · simp only [along, v, Bool.false_eq_true, if_false]
      exact continuous_id.prodMk continuous_const
    · simp only [along, v, if_true]
      exact continuous_const.prodMk continuous_id
  have openI : IsOpen I := isOpen_interior.preimage cont
  have lowBound : BddBelow X := ⟨s.lo, fun _ hx => hx.1.1⟩
  have highBound : BddAbove X := ⟨s.hi, fun _ hx => hx.1.2⟩
  let l := sInf X
  let r := sSup X
  have lower : s.lo ≤ l := le_csInf nonempty fun _ hx => hx.1.1
  have upper : r ≤ s.hi := csSup_le nonempty fun _ hx => hx.1.2
  have gap : l < r := by
    obtain ⟨x, hx⟩ := nonempty
    have close : x ∈ closure (Set.Ioo s.lo s.hi) := by
      rw [closure_Ioo s.length_pos.ne]
      exact hx.1
    have openNonempty := (mem_closure_iff.mp close) I openI hx.2
    obtain ⟨a, b, ab, range⟩ := (openI.inter isOpen_Ioo).exists_Ioo_subset openNonempty
    obtain ⟨y, ay, yb⟩ := exists_between ab
    obtain ⟨z, yz, zb⟩ := exists_between yb
    have hy := range ⟨ay, yb⟩
    have hz := range ⟨ay.trans yz, zb⟩
    exact (csInf_le lowBound ⟨Set.Ioo_subset_Icc_self hy.2, hy.1⟩).trans_lt
      (yz.trans_le (le_csSup highBound ⟨Set.Ioo_subset_Icc_self hz.2, hz.1⟩))
  have middle {x : ℝ} (hx : x ∈ Set.Ioo l r) : along s x ∈ interior P := by
    obtain ⟨a, ha, ax⟩ := (csInf_lt_iff lowBound nonempty).mp hx.1
    obtain ⟨b, hb, xb⟩ := (lt_csSup_iff highBound nonempty).mp hx.2
    exact con.out ha.2 hb.2 ⟨ax.le, xb.le⟩
  let boundary : Set ℝ := {x | along s x ∈ frontier P}
  have closed : IsClosed boundary := isClosed_frontier.preimage cont
  have leftSide (lt : s.lo < l) : Set.Icc s.lo l ⊆ boundary := by
    rw [← closure_Ioo lt.ne]
    apply closure_minimal _ closed
    intro x hx
    have hfull : x ∈ Set.Icc s.lo s.hi := ⟨hx.1.le, hx.2.le.trans (gap.le.trans upper)⟩
    exact ⟨subset_closure (sub (along_mem.mpr hfull)),
      fun inside => hx.2.not_ge (csInf_le lowBound ⟨hfull, inside⟩)⟩
  have rightSide (lt : r < s.hi) : Set.Icc r s.hi ⊆ boundary := by
    rw [← closure_Ioo lt.ne]
    apply closure_minimal _ closed
    intro x hx
    have hfull : x ∈ Set.Icc s.lo s.hi := ⟨lower.trans (gap.le.trans hx.1.le), hx.2.le⟩
    exact ⟨subset_closure (sub (along_mem.mpr hfull)),
      fun inside => hx.1.not_ge (le_csSup highBound ⟨hfull, inside⟩)⟩
  let left := optional_segment s s.lo l
  let right := optional_segment s r s.hi
  let center := subsegment s l r gap
  let G := insert center (left ∪ right)
  have card : G.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (optional_card ..) (optional_card ..))))
  refine ⟨G, card, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := on_rod hp
    by_cases before : x < l
    · have lt := hx.1.trans_lt before
      exact ⟨subsegment s s.lo l lt, Finset.mem_insert_of_mem
        (Finset.mem_union_left right (in_optional s lt)), along_mem.mpr ⟨hx.1, before.le⟩⟩
    by_cases after : r < x
    · have lt := after.trans_le hx.2
      exact ⟨subsegment s r s.hi lt, Finset.mem_insert_of_mem
        (Finset.mem_union_right left (in_optional s lt)), along_mem.mpr ⟨after.le, hx.2⟩⟩
    · exact ⟨center, Finset.mem_insert_self _ _, along_mem.mpr ⟨le_of_not_gt before, le_of_not_gt after⟩⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with eq | rem
    · subst t
      exact ⟨inside_segment gap lower upper, Or.inl fun _ hx => middle hx⟩
    rcases Finset.mem_union.mp rem with h | h
    · obtain ⟨lt, rfl⟩ := mem_optional h
      refine ⟨inside_segment lt le_rfl (gap.le.trans upper), Or.inr ?_⟩
      intro p hp
      obtain ⟨x, hx, rfl⟩ := on_rod hp
      exact leftSide lt hx
    · obtain ⟨lt, rfl⟩ := mem_optional h
      refine ⟨inside_segment lt (lower.trans gap.le) le_rfl, Or.inr ?_⟩
      intro p hp
      obtain ⟨x, hx, rfl⟩ := on_rod hp
      exact rightSide lt hx

end Lax610153Proofs
