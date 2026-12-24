import Lax610153.Regions
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.Finset.Max

/-! Use consecutive members of a finite prefix chain as rank brackets. -/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions

/-- Rank a mark by the first member of the chain whose interior contains
it. The difference between that member and its predecessor guards the
rank, even where consecutive prefixes have a common frontier. -/
theorem finite_prefix_brackets {P : Region} (D : Finset Region)
    (empty : ∅ ∈ D) (full : P ∈ D) (sub : ∀ A ∈ D, A ⊆ P)
    (nested : ∀ A ∈ D, ∀ B ∈ D, A ⊆ B ∨ B ⊆ A) :
    ∃ (α : Type) (order : LinearOrder α) (rank : Point → α) (lower prefixAt : α → Region),
      letI := order
      Monotone prefixAt ∧
      (∀ r, lower r ∈ D ∧ prefixAt r ∈ D ∧ lower r ⊆ prefixAt r ∧
        ∀ A ∈ D, A ⊆ lower r ∨ prefixAt r ⊆ A) ∧
      (∀ p ∈ interior P, ∀ r, p ∉ closure (prefixAt r \ lower r) →
        (p ∈ interior (prefixAt r) → rank p < r) ∧ (p ∉ prefixAt r → r < rank p)) := by
  classical
  have chain : IsChain (· ≤ ·) (D : Set Region) := fun A hA B hB _ => nested A hA B hB
  let α := ↥D
  let order : LinearOrder α := chain.linearOrder
  let : LinearOrder α := order
  let bottom : α := ⟨∅, empty⟩
  let top : α := ⟨P, full⟩
  let entered (p : Point) := (Finset.univ : Finset α).filter (fun A => p ∈ interior A.val)
  let rank (p : Point) : α := if h : (entered p).Nonempty then (entered p).min' h else top
  let earlier (r : α) := (Finset.univ : Finset α).filter (· < r)
  let pred (r : α) : α := if h : (earlier r).Nonempty then (earlier r).max' h else bottom
  have first (p : Point) (hp : p ∈ interior P) :
      p ∈ interior (rank p).val ∧ ∀ t : α, p ∈ interior t.val → rank p ≤ t := by
    have existsTop : top ∈ entered p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, interior_mono (sub P full) hp⟩
    have ne : (entered p).Nonempty := ⟨top, existsTop⟩
    dsimp only [rank]
    rw [dif_pos ne]
    exact ⟨(Finset.mem_filter.mp ((entered p).min'_mem ne)).2,
      fun t hit => (entered p).min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hit⟩)⟩
  have predLess (r : α) : pred r < r ∨ (pred r).val = ∅ := by
    by_cases h : (earlier r).Nonempty
    · left
      dsimp only [pred]
      rw [dif_pos h]
      exact (Finset.mem_filter.mp ((earlier r).max'_mem h)).2
    · right
      simp [pred, h, bottom]
  have predBound (r : α) : (pred r).val ⊆ r.val :=
    (predLess r).elim (fun lt => lt.le) (fun eq => eq.symm ▸ Set.empty_subset r.val)
  refine ⟨α, order, rank, fun r => (pred r).val, Subtype.val,
    fun _ _ h => h, ?_, ?_⟩
  · intro r
    refine ⟨(pred r).property, r.property, predBound r, ?_⟩
    intro A hA
    let a : α := ⟨A, hA⟩
    by_cases h : a < r
    · have ha : a ∈ earlier r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have nonempty : (earlier r).Nonempty := ⟨a, ha⟩
      left
      change a ≤ pred r
      dsimp only [pred]
      rw [dif_pos nonempty]
      exact (earlier r).le_max' a ha
    · exact Or.inr (le_of_not_gt h)
  · intro p hp r away
    have read := first p hp
    constructor
    · intro inside
      have below : p ∈ interior (pred r).val := by
        apply interior_maximal _ (isOpen_interior.sdiff isClosed_closure) ⟨inside, away⟩
        intro z hz
        by_contra out
        exact hz.2 (subset_closure ⟨interior_subset hz.1, out⟩)
      rcases predLess r with hlt | e
      · exact (read.2 _ below).trans_lt hlt
      · rw [e, interior_empty] at below
        exact below.elim
    · intro outside
      apply lt_of_not_ge
      intro le
      exact outside (le (interior_subset read.1))

end Lax610153Proofs
