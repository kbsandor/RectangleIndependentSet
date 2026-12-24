import Lax610153Proofs.UpdateTheorem

namespace Lax610153Proofs

private theorem old_run_bound (fresh : ℕ → Prop) [DecidablePred fresh] (n : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ n ∧ (∀ i, l ≤ i → i < r → ¬ fresh i) ∧
      (l = 0 ∨ (0 < l ∧ fresh (l - 1))) ∧ (r = n ∨ (r < n ∧ fresh r)) ∧
      n + 1 ≤ (((Finset.range n).filter fresh).card + 1) * (r - l + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let F := (Finset.range n).filter fresh
    rcases F.eq_empty_or_nonempty with empty | nonempty
    · refine ⟨0, n, Nat.zero_le _, le_rfl, ?_, Or.inl rfl, Or.inl rfl, ?_⟩
      · intro i _ hi isFresh
        have mem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, isFresh⟩
        simp [empty] at mem
      · change n + 1 ≤ (F.card + 1) * (n - 0 + 1)
        simp [empty]
    · let m := F.max' nonempty
      have hm : m ∈ F := Finset.max'_mem F nonempty
      have hmN := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have new := (Finset.mem_filter.mp hm).2
      have last : ∀ i ∈ F, i ≤ m := fun i hi => Finset.le_max' F i hi
      let earlier := (Finset.range m).filter fresh
      have split : F = insert m earlier := by
        ext i
        constructor
        · intro hi
          have le := last i hi
          rcases le.eq_or_lt with eq | lt
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · exact Finset.mem_insert.mpr (Or.inr
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt, (Finset.mem_filter.mp hi).2⟩))
        · intro hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hm
          · obtain ⟨range, prop⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr ((Finset.mem_range.mp range).trans hmN), prop⟩
      have out : m ∉ earlier := fun hi => (Nat.lt_irrefl m)
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have count : F.card = earlier.card + 1 := by rw [split, Finset.card_insert_of_notMem out]
      obtain ⟨l, r, lr, rm, old, left, right, bound⟩ := ih m hmN
      have estimate (k : ℕ) (earlierFits : r - l + 1 ≤ k) (tailFits : n - (m + 1) + 1 ≤ k) :
          n + 1 ≤ (F.card + 1) * k := calc
        n + 1 = (m + 1) + (n - (m + 1) + 1) := by omega
        _ ≤ (earlier.card + 1) * k + k :=
          Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ earlierFits)) tailFits
        _ = (F.card + 1) * k := by
          rw [count]
          exact (Nat.succ_mul (earlier.card + 1) k).symm
      by_cases tailFits : n - (m + 1) + 1 ≤ r - l + 1
      · have right' : r < n ∧ fresh r := by
          rcases right with rfl | right
          · exact ⟨hmN, new⟩
          · exact ⟨right.1.trans hmN, right.2⟩
        exact ⟨l, r, lr, rm.trans hmN.le, old, left, Or.inr right', estimate _ le_rfl tailFits⟩
      · refine ⟨m + 1, n, hmN, le_rfl, ?_, Or.inr ⟨Nat.succ_pos _, ?_⟩, Or.inl rfl,
          estimate _ (le_of_not_ge tailFits) le_rfl⟩
        · intro i mi hi isFresh
          have mem : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, isFresh⟩
          exact (Nat.not_succ_le_self m) (mi.trans (last i mem))
        · simpa only [Nat.add_sub_cancel] using new

/-- With fewer than `b` fresh indices and at least one fresh index, some run
of old indices adjacent to a fresh one has length plus one at least
`(n+1)/b` in the cross-multiplied count. -/
theorem longest_run (n b : ℕ) (fresh : ℕ → Prop) [DecidablePred fresh]
    (someNew : ∃ i < n, fresh i) (few : ((Finset.range n).filter fresh).card < b) :
    ∃ l r : ℕ, l ≤ r ∧ r ≤ n ∧ (∀ i, l ≤ i → i < r → ¬ fresh i) ∧
      ((0 < l ∧ fresh (l - 1)) ∨ (r < n ∧ fresh r)) ∧
      n + 1 ≤ b * (r - l + 1) := by
  obtain ⟨l, r, lr, rn, old, left, right, count⟩ := old_run_bound fresh n
  have adjacent : (0 < l ∧ fresh (l - 1)) ∨ (r < n ∧ fresh r) := by
    rcases left with rfl | left
    · rcases right with rfl | right
      · obtain ⟨i, hi, new⟩ := someNew
        exact (old i (Nat.zero_le _) hi new).elim
      · exact Or.inr right
    · exact Or.inl left
  exact ⟨l, r, lr, rn, old, adjacent, count.trans (Nat.mul_le_mul_right _ few)⟩

end Lax610153Proofs
