import Lax610153Proofs.ReturnBlocks

namespace Lax610153Proofs
open Lax610153.Returns

theorem moving_block_rows {h : ℝ ≃o ℝ} {n : ℝ → ℤ} {s : ℕ} {z : ℝ}
    (num : Numbering h n) (r : Fin s) (moves : h z ≠ z) :
    ∃ I : ℕ → Set ℝ,
      (∀ i < s, (I i).Nonempty ∧ (I i).OrdConnected) ∧
      (∀ i j, i < s → j < s → i ≠ j → Disjoint (I i) (I j)) ∧
      (∀ x, x ∈ block h n s r z ↔ ∃ i < s, x ∈ I i) ∧
      (∀ i, i + 1 < s → h '' I i = I (i + 1)) ∧
      (∀ x ∈ I (s - 1), h x ∉ block h n s r z) ∧
      (∀ x ∈ I 0, h.symm x ∉ block h n s r z) := by
  have hs : 0 < s := Nat.zero_lt_of_lt r.isLt
  have positive : (0 : ℤ) < s := Int.natCast_pos.mpr hs
  let q := (n z - (r.val : ℤ)) / (s : ℤ)
  let first := q * (s : ℤ) + (r.val : ℤ)
  have block_iff (x : ℝ) : x ∈ block h n s r z ↔
      x ∈ component h z ∧ first ≤ n x ∧ n x < first + (s : ℤ) := by
    unfold block
    rw [if_neg moves]
    change (x ∈ component h z ∧ (n x - (r.val : ℤ)) / (s : ℤ) = q) ↔ _
    rw [Int.ediv_eq_iff_of_pos positive]
    dsimp only [first]
    constructor
    · rintro ⟨hx, lo, hi⟩
      exact ⟨hx, by omega, by omega⟩
    · rintro ⟨hx, lo, hi⟩
      exact ⟨hx, by omega, by omega⟩
  obtain ⟨u, hu, O, orbit, key⟩ := num.intervals z moves
  let I (i : ℕ) := O (first + (i : ℤ))
  have rowComp {i : ℕ} {x : ℝ} (hx : x ∈ I i) : x ∈ component h z :=
    (component_same hu).symm ▸ (orbit.whole x).mpr ⟨_, hx⟩
  have rowNumber {i : ℕ} {x : ℝ} (hx : x ∈ I i) : n x = first + (i : ℤ) :=
    (key x (rowComp hx) _).mp hx
  have moving {x : ℝ} (hx : x ∈ component h z) : h x ≠ x :=
    hx x ⟨min_le_right _ _, le_max_right _ _⟩
  refine ⟨I, fun i _ => orbit.intervals (first + (i : ℤ)), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ distinct
    exact orbit.apart (first + (i : ℤ)) (first + (j : ℤ)) (by omega)
  · intro x
    rw [block_iff]
    constructor
    · rintro ⟨hx, lower, upper⟩
      let i := (n x - first).toNat
      have castI : (i : ℤ) = n x - first := Int.toNat_of_nonneg (by omega)
      have hi : i < s := by omega
      exact ⟨i, hi, (key x hx _).mpr (by omega)⟩
    · rintro ⟨i, hi, hx⟩
      have index := rowNumber hx
      exact ⟨rowComp hx, by omega, by omega⟩
  · intro i _
    change h '' O (first + (i : ℤ)) = O (first + ((i + 1 : ℕ) : ℤ))
    rw [orbit.next, Int.natCast_succ, add_assoc]
  · intro x hx included
    have index := rowNumber hx
    have nextIndex := num.next x (moving (rowComp hx))
    have upper := ((block_iff _).mp included).2.2
    omega
  · intro x hx included
    obtain ⟨prevComp, lower, _⟩ := (block_iff _).mp included
    have prevIndex := num.next (h.symm x) (moving prevComp)
    rw [h.apply_symm_apply] at prevIndex
    have index := rowNumber hx
    omega

end Lax610153Proofs
