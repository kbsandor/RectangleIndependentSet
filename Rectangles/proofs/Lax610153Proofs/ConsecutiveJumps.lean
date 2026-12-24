import Lax610153.Readings
import Lax610153Proofs.ActualTrace
import Mathlib.Data.Finset.Sort

namespace Lax610153Proofs
open Lax610153.Traversals Lax610153.Walks Lax610153.TimeRanges Lax610153.Orientation
open scoped Classical

/-- The selected occurrences in a trace can be listed in order.
Consecutive occurrences are separated only by old steps. -/
theorem traversal_list {P E : Lax610153.Walks.System} {n : ℕ} {a : ℕ → Tick}
    (go : follows P n a) :
    let V := (Finset.range n).filter (fun i => E (a i) (other (a (i + 1))))
    ∃ idx : ℕ → ℕ, (∀ i < V.card, idx i ∈ V) ∧
      (∀ i j, i < j → j < V.card → idx i < idx j) ∧
      (∀ i ∈ V, ∃ j < V.card, idx j = i) ∧
      ∀ i, i + 1 < V.card →
        jump P E (a (idx i), other (a (idx i + 1)))
          (a (idx (i + 1)), other (a (idx (i + 1) + 1))) := by
  intro V
  let enumerate := V.orderEmbOfFin rfl
  let idx (i : ℕ) := if hi : i < V.card then enumerate ⟨i, hi⟩ else 0
  have eval {i : ℕ} (hi : i < V.card) : idx i = enumerate ⟨i, hi⟩ := dif_pos hi
  have inside (i : ℕ) (hi : i < V.card) : idx i ∈ V := by
    rw [eval hi]
    exact V.orderEmbOfFin_mem rfl _
  have order {i j : ℕ} (hi : i < V.card) (hj : j < V.card) : idx i < idx j ↔ i < j := by
    rw [eval hi, eval hj]
    exact enumerate.lt_iff_lt
  have complete (i : ℕ) (hi : i ∈ V) : ∃ j < V.card, idx j = i := by
    have inImage : i ∈ Set.range enumerate := by
      simpa only [enumerate, V.range_orderEmbOfFin rfl, Finset.mem_coe] using hi
    obtain ⟨j, eq⟩ := inImage
    exact ⟨j.val, j.isLt, (eval j.isLt).trans eq⟩
  refine ⟨idx, inside, fun i j less hj => (order (less.trans hj) hj).mpr less, complete, ?_⟩
  intro i next
  have here := (Nat.lt_succ_self i).trans next
  let l := idx i
  let r := idx (i + 1)
  have lr : l < r := (order here next).mpr (Nat.lt_succ_self i)
  have newLeft : l < n ∧ E (a l) (other (a (l + 1))) := by
    simpa only [l, V, Finset.mem_filter, Finset.mem_range] using inside i here
  have newRight : r < n ∧ E (a r) (other (a (r + 1))) := by
    simpa only [r, V, Finset.mem_filter, Finset.mem_range] using inside (i + 1) next
  refine ⟨newLeft.2, newRight.2, r - (l + 1), ?_⟩
  rw [other_other]
  let b (j : ℕ) := a (l + 1 + j)
  have path : follows (old P E) (r - (l + 1)) b := by
    intro j hj
    have before : l < l + 1 + j := by omega
    have after : l + 1 + j < r := by omega
    have inTrace : l + 1 + j < n := after.trans newRight.1
    have noNew : ¬E (a (l + 1 + j)) (other (a (l + 1 + j + 1))) := by
      intro newStep
      have mem : l + 1 + j ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inTrace, newStep⟩
      obtain ⟨k, hk, eq⟩ := complete _ mem
      have left : i < k := (order here hk).mp (show l < idx k from eq.symm ▸ before)
      have right : k < i + 1 := (order hk next).mp (show idx k < r from eq.symm ▸ after)
      omega
    simpa only [old, b, Nat.add_assoc] using And.intro (go _ inTrace) noNew
  have endIndex : l + 1 + (r - (l + 1)) = r := Nat.add_sub_of_le (Nat.succ_le_of_lt lr)
  have steps := follows_journey path
  change journey (old P E) (r - (l + 1)) (a (l + 1 + 0)) (a (l + 1 + (r - (l + 1)))) at steps
  simpa only [Nat.add_zero, endIndex] using steps

end Lax610153Proofs
