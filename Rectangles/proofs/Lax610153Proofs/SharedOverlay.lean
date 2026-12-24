import Lax610153.Transfer
import Lax610153Proofs.Overlay

namespace Lax610153Proofs

private theorem choose_interval_ends {ι : Type} {A : Set ι} {U : ι → Set ℝ}
    (h : ∀ i ∈ A, ∃ l r, l < r ∧ U i = Set.Ioo l r) :
    ∃ l r : ι → ℝ, ∀ i ∈ A, U i = Set.Ioo (l i) (r i) := by
  classical
  choose l r _ eq using fun i : A => h i i.2
  exact ⟨fun i => if hi : i ∈ A then l ⟨i, hi⟩ else 0,
    fun i => if hi : i ∈ A then r ⟨i, hi⟩ else 0,
    fun i hi => by simpa [hi] using eq ⟨i, hi⟩⟩

private theorem interval_index_of_common_point {ι : Type} {l r : ι → ℝ}
    {i j : ι} (dis : i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j)))
    {x : ℝ} (li : l i ≤ x) (ri : x < r i) (lj : l j ≤ x) (rj : x < r j) :
    i = j := by
  by_contra diff
  obtain ⟨y, xy, upper⟩ := exists_between (lt_min ri rj)
  exact Set.disjoint_left.mp (dis diff)
    ⟨li.trans_lt xy, upper.trans_le (min_le_left _ _)⟩
    ⟨lj.trans_lt xy, upper.trans_le (min_le_right _ _)⟩

/-- Charge each overlap on a common key to the interval with the later left endpoint,
breaking ties in favor of the first collection. -/
theorem keyed_overlay {α β κ : Type} {A : Set α} {B : Set β}
    (ha : A.Finite) (hb : B.Finite) (U : α → Set ℝ) (V : β → Set ℝ) (f : α → κ) (g : β → κ)
    (a : ∀ i ∈ A, ∃ l r, l < r ∧ U i = Set.Ioo l r)
    (b : ∀ j ∈ B, ∃ l r, l < r ∧ V j = Set.Ioo l r)
    (disA : ∀ i j, i ∈ A → j ∈ A → f i = f j → i ≠ j → Disjoint (U i) (U j))
    (disB : ∀ i j, i ∈ B → j ∈ B → g i = g j → i ≠ j → Disjoint (V i) (V j)) :
    {z : α × β | z.1 ∈ A ∧ z.2 ∈ B ∧ f z.1 = g z.2 ∧ (U z.1 ∩ V z.2).Nonempty}.ncard ≤
      A.ncard + B.ncard := by
  classical
  obtain ⟨l, r, old⟩ := choose_interval_ends a
  obtain ⟨u, v, fresh⟩ := choose_interval_ends b
  let O : Set (α × β) := {z | z.1 ∈ A ∧ z.2 ∈ B ∧ f z.1 = g z.2 ∧
    (U z.1 ∩ V z.2).Nonempty}
  let target := ha.toFinset.disjSum hb.toFinset
  let charge (z : α × β) : α ⊕ β := if u z.2 ≤ l z.1 then Sum.inl z.1 else Sum.inr z.2
  have lands : ∀ z ∈ O, charge z ∈ (target : Set (α ⊕ β)) := by
    intro z hz
    have hzA := ha.mem_toFinset.mpr hz.1
    have hzB := hb.mem_toFinset.mpr hz.2.1
    by_cases le : u z.2 ≤ l z.1
    · simpa [charge, target, le] using hzA
    · simpa [charge, target, le] using hzB
  have ends {z : α × β} (hz : z ∈ O) : l z.1 < v z.2 ∧ u z.2 < r z.1 := by
    obtain ⟨x, hx, hy⟩ := hz.2.2.2
    rw [old _ hz.1] at hx
    rw [fresh _ hz.2.1] at hy
    exact ⟨hx.1.trans hy.2, hy.1.trans hx.2⟩
  have inj : Set.InjOn charge O := by
    intro p hp q hq eq
    by_cases pA : u p.2 ≤ l p.1 <;> by_cases qA : u q.2 ≤ l q.1
    · have i : p.1 = q.1 := Sum.inl.inj (by simpa only [charge, pA, qA, if_true] using eq)
      have key : g p.2 = g q.2 := hp.2.2.1.symm.trans ((congrArg f i).trans hq.2.2.1)
      have d (diff : p.2 ≠ q.2) : Disjoint (Set.Ioo (u p.2) (v p.2)) (Set.Ioo (u q.2) (v q.2)) := by
        rw [← fresh _ hp.2.1, ← fresh _ hq.2.1]
        exact disB _ _ hp.2.1 hq.2.1 key diff
      have j := interval_index_of_common_point d pA (ends hp).1
        (i ▸ qA) (i ▸ (ends hq).1)
      exact Prod.ext i j
    · simp [charge, pA, qA] at eq
    · simp [charge, pA, qA] at eq
    · have j : p.2 = q.2 := Sum.inr.inj (by simpa only [charge, pA, qA, if_false] using eq)
      have key : f p.1 = f q.1 := hp.2.2.1.trans ((congrArg g j).trans hq.2.2.1.symm)
      have d (diff : p.1 ≠ q.1) : Disjoint (Set.Ioo (l p.1) (r p.1)) (Set.Ioo (l q.1) (r q.1)) := by
        rw [← old _ hp.1, ← old _ hq.1]
        exact disA _ _ hp.1 hq.1 key diff
      have i := interval_index_of_common_point d (le_of_not_ge pA) (ends hp).2
        (j ▸ le_of_not_ge qA) (j ▸ (ends hq).2)
      exact Prod.ext i j
  calc
    O.ncard ≤ (target : Set (α ⊕ β)).ncard :=
      Set.ncard_le_ncard_of_injOn charge lands inj target.finite_toSet
    _ = A.ncard + B.ncard := by
      rw [Set.ncard_coe_finset]
      change (ha.toFinset.disjSum hb.toFinset).card = A.ncard + B.ncard
      rw [Finset.card_disjSum, ← Set.ncard_eq_toFinset_card A ha, ← Set.ncard_eq_toFinset_card B hb]

end Lax610153Proofs
