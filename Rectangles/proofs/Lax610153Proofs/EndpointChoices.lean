import Mathlib.Data.Set.Function

namespace Lax610153Proofs

theorem two_signs {α ι : Type} (U : α → Set ι) (idx sense : α → ι → Bool)
    (inj : ∀ C, Set.InjOn (idx C) (U C)) (diff : ∀ C, Set.InjOn (sense C) (U C)) :
    ∃ s : α → Bool → Bool, (∀ C b, s C (!b) = !(s C b)) ∧
      ∀ C i, i ∈ U C → s C (idx C i) = sense C i := by
  classical
  let s (C : α) (b : Bool) : Bool :=
    if h : (U C).Nonempty then
      if b = idx C h.choose then sense C h.choose else !(sense C h.choose)
    else b
  refine ⟨s, ?_, ?_⟩
  · intro C b
    by_cases h : (U C).Nonempty
    · simp only [s, dif_pos h]
      cases idx C h.choose <;> cases b <;> simp
    · simp [s, h]
  · intro C i hi
    have h : (U C).Nonempty := ⟨i, hi⟩
    simp only [s, dif_pos h]
    by_cases same : idx C i = idx C h.choose
    · rw [if_pos same, inj C hi h.choose_spec same]
    · rw [if_neg same]
      have different : sense C i ≠ sense C h.choose :=
        fun eq => same (congrArg (idx C) (diff C hi h.choose_spec eq))
      exact (Bool.eq_not_of_ne different).symm

end Lax610153Proofs
