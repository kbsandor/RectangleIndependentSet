import Lax610153.GridIndex
import Mathlib.Order.Interval.Finset.Nat

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.GridIndex

private def walksThrough {α : Type} (L : α → α → Prop) (fixed : α → Prop)
    (m : ℕ) (x : ℕ → α) : Prop :=
  (∀ i < m, L (x i) (x (i+1))) ∧ ∀ i, 0 < i → i < m → ¬fixed (x i)

private theorem reverse_free {α : Type} {G : α → α → Prop} {fixed : α → Prop}
    (sym : ∀ x y, G x y → G y x) {p q : α} (h : freeSteps G fixed p q) :
    freeSteps G fixed q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ edge ih =>
    exact (Relation.ReflTransGen.single ⟨sym _ _ edge.1,edge.2.2,edge.2.1⟩).trans ih

private theorem enumerate_free {α : Type} {G : α → α → Prop} {fixed : α → Prop}
    {p q : α} (startFree : ¬fixed p) (h : freeSteps G fixed p q) :
    ∃ m : ℕ, ∃ x : ℕ → α, x 0 = p ∧ x m = q ∧
      (∀ i < m, G (x i) (x (i+1))) ∧ ∀ i ≤ m, ¬fixed (x i) := by
  induction h with
  | refl => exact ⟨0, fun _ => p, rfl, rfl, by simp, fun _ _ => startFree⟩
  | @tail a b _ edge ih =>
    obtain ⟨m,x,first,last,steps,free⟩ := ih
    let y (j : ℕ) := if j ≤ m then x j else b
    refine ⟨m+1, y, by simpa [y] using first, by simp [y], ?_, ?_⟩
    · intro j hj
      by_cases previous : j < m
      · simpa only [y, if_pos previous.le, if_pos (by omega : j+1 ≤ m)] using steps j previous
      · have atEnd : j = m := by omega
        subst j
        simpa only [y, if_pos (le_rfl : m ≤ m), if_neg (by omega : ¬ m+1 ≤ m), last]
          using edge.1
    · intro j hj
      by_cases old : j ≤ m
      · simpa only [y, if_pos old] using free j old
      · simpa only [y, if_neg old] using edge.2.2

private theorem enumerate_joined {α : Type} {G L : α → α → Prop} {fixed : α → Prop}
    (sym : ∀ x y, G x y → G y x) (base : ∀ x y, G x y → L x y)
    {p q : α} (h : joined G fixed p q) :
    ∃ m : ℕ, ∃ x : ℕ → α, x 0 = p ∧ x m = q ∧ walksThrough L fixed m x := by
  rcases h with ⟨_,_,direct⟩ | ⟨root,rootFree,left,right⟩
  · let y (j : ℕ) := if j = 0 then p else q
    refine ⟨1,y,rfl,rfl,⟨?_,?_⟩⟩
    · intro j hj
      have z : j = 0 := by omega
      subst j
      exact base p q direct
    · intro j low high
      omega
  · obtain ⟨_,a,pa,ap⟩ := left
    obtain ⟨_,b,pb,bq⟩ := right
    have aFree : ¬fixed a := by
      cases pa with
      | refl => exact rootFree
      | tail _ e => exact e.2.2
    obtain ⟨m,x,first,last,steps,free⟩ := enumerate_free aFree ((reverse_free sym pa).trans pb)
    let y (j : ℕ) := if j = 0 then p else if j ≤ m+1 then x (j-1) else q
    refine ⟨m+2,y,by simp [y],by simp [y, show ¬ m+2 ≤ m+1 by omega],⟨?_,?_⟩⟩
    · intro j hj
      by_cases atFirst : j = 0
      · subst j
        simpa [y, first] using base p a (sym a p ap)
      · by_cases atLast : j = m+1
        · subst j
          simpa [y,last,show ¬ m+2 ≤ m+1 by omega,show m+1+1 = m+2 by omega]
            using base b q bq
        · have index : j-1 < m := by omega
          have nextIndex : j+1-1 = (j-1)+1 := by omega
          simpa only [y, if_neg atFirst, if_neg (by omega : j+1 ≠ 0),
            if_pos (by omega : j ≤ m+1), if_pos (by omega : j+1 ≤ m+1), nextIndex]
            using base _ _ (steps (j-1) index)
    · intro j hj small
      simpa only [y, if_neg hj.ne', if_pos (by omega : j ≤ m+1)] using free (j-1) (by omega)

private theorem remove_between {α : Type} {L : α → α → Prop} {fixed : α → Prop}
    {m a b : ℕ} {x : ℕ → α} (walk : walksThrough L fixed m x)
    (gap : a+1 < b) (fits : b ≤ m) (shortcut : L (x a) (x b)) :
    ∃ k < m, ∃ y, y 0 = x 0 ∧ y k = x m ∧ walksThrough L fixed k y := by
  let skip := b - (a+1)
  let k := m - skip
  let y (j : ℕ) := if j ≤ a then x j else x (j+skip)
  have sync : a+1+skip = b := by dsimp [skip]; omega
  have ends : k+skip = m := by dsimp [k]; omega
  have room : a+1 ≤ k := by dsimp [k]; omega
  have shorter : k < m := by dsimp [k]; omega
  refine ⟨k, shorter, y, by simp [y], by simp only [y, if_neg (by omega : ¬ k ≤ a), ends], ⟨?_,?_⟩⟩
  · intro j hj
    rcases lt_trichotomy j a with early | atA | late
    · simpa only [y, if_pos early.le, if_pos (by omega : j+1 ≤ a)] using walk.1 j (by omega)
    · subst j
      simpa only [y, if_pos (le_rfl : a ≤ a), if_neg (by omega : ¬ a+1 ≤ a), sync] using shortcut
    · simpa only [y, if_neg (not_le.mpr late), if_neg (by omega : ¬ j+1 ≤ a),
        show j+1+skip = j+skip+1 by omega] using walk.1 (j+skip) (by omega)
  · intro j pos hj
    by_cases early : j ≤ a
    · simpa only [y, if_pos early] using walk.2 j pos (by omega)
    · simpa only [y, if_neg early] using walk.2 (j+skip) (by omega) (by omega)

private theorem shortest_internal {L : Site → Site → Prop}
    {fixed : Site → Prop} {X Y : Finset ℤ}
    (support : ∀ x y, L x y → (x.1 = y.1 ∧ x.1 ∈ X) ∨ (x.2 = y.2 ∧ x.2 ∈ Y))
    (merge : ∀ x y z, L x y → L y z → ¬fixed y →
      (x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) → L x z)
    {m : ℕ} {x : ℕ → Site} (walk : walksThrough L fixed m x)
    (shortest : ¬ ∃ k < m, ∃ y, y 0 = x 0 ∧ y k = x m ∧ walksThrough L fixed k y) :
    Set.MapsTo x (↑(Finset.Ioo 0 m) : Set ℕ) (↑(X ×ˢ Y) : Set Site) ∧
      Set.InjOn x (↑(Finset.Ioo 0 m) : Set ℕ) := by
  have noMerge (i : ℕ) (pos : 0 < i) (hi : i < m)
      (collinear : (x (i-1)).1 = (x i).1 ∧ (x i).1 = (x (i+1)).1 ∨
        (x (i-1)).2 = (x i).2 ∧ (x i).2 = (x (i+1)).2) : False := by
    have before : L (x (i-1)) (x i) := by
      simpa only [show i-1+1 = i by omega] using walk.1 (i-1) (by omega)
    exact shortest (remove_between walk (a := i-1) (b := i+1) (by omega) (by omega)
      (merge _ _ _ before (walk.1 i hi) (walk.2 i pos hi) collinear))
  constructor
  · intro i hi
    obtain ⟨pos, hi⟩ := Finset.mem_Ioo.mp hi
    have before : L (x (i-1)) (x i) := by
      simpa only [show i-1+1 = i by omega] using walk.1 (i-1) (by omega)
    rcases support _ _ before with ⟨prev, prevIn⟩ | ⟨prev, prevIn⟩ <;>
      rcases support _ _ (walk.1 i hi) with ⟨next, nextIn⟩ | ⟨next, nextIn⟩
    · exact (noMerge i pos hi (Or.inl ⟨prev,next⟩)).elim
    · exact Finset.mem_product.mpr ⟨prev ▸ prevIn,nextIn⟩
    · exact Finset.mem_product.mpr ⟨nextIn,prev ▸ prevIn⟩
    · exact (noMerge i pos hi (Or.inr ⟨prev,next⟩)).elim
  · intro i hi j hj eq
    have repeated {u v : ℕ} (uv : u < v) (hv : v < m) (same : x u = x v) : False := by
      have leap : L (x u) (x (v+1)) := by rw [same]; exact walk.1 v hv
      exact shortest (remove_between walk (a := u) (b := v+1) (by omega) (by omega) leap)
    rcases lt_trichotomy i j with ij | same | ji
    · exact (repeated ij (Finset.mem_Ioo.mp hj).2 eq).elim
    · exact same
    · exact (repeated ji (Finset.mem_Ioo.mp hi).2 eq.symm).elim

/-- A shortest connection has distinct internal vertices. Each internal
vertex changes axis, so it lies at an intersection of the two coordinate
sets. Its endpoints stay prescribed. -/
theorem short_connections (G : Site → Site → Prop) (fixed : Site → Prop)
    (sym : ∀ x y, G x y → G y x) (X Y : Finset ℤ) (L : Site → Site → Prop)
    (base : ∀ x y, G x y → L x y)
    (support : ∀ x y, L x y → (x.1 = y.1 ∧ x.1 ∈ X) ∨ (x.2 = y.2 ∧ x.2 ∈ Y))
    (merge : ∀ x y z, L x y → L y z → ¬fixed y →
      (x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) → L x z)
    {p q : Site} (h : joined G fixed p q) (diff : p ≠ q) :
    ∃ m ≤ X.card * Y.card + 1, ∃ x : ℕ → Site,
      x 0 = p ∧ x m = q ∧ (∀ i < m, L (x i) (x (i+1))) ∧
        ∀ i, 0 < i → i < m → ¬fixed (x i) := by
  classical
  let viable (m : ℕ) := ∃ x, x 0 = p ∧ x m = q ∧ walksThrough L fixed m x
  have existsWalk : ∃ m, viable m := enumerate_joined sym base h
  let m := Nat.find existsWalk
  obtain ⟨x, first, last, walk⟩ := Nat.find_spec existsWalk
  have pos : 0 < m := by
    by_contra! nonpos
    have zero : m = 0 := by omega
    exact diff (first.symm.trans ((congrArg x zero).symm.trans last))
  have shortest : ¬ ∃ k < m, ∃ y, y 0 = x 0 ∧ y k = x m ∧ walksThrough L fixed k y := by
    rintro ⟨k, smaller, y, sy, ey, good⟩
    exact smaller.not_ge (Nat.find_min' existsWalk ⟨y, sy.trans first, ey.trans last, good⟩)
  obtain ⟨maps, injective⟩ := shortest_internal support merge walk shortest
  have count := Finset.card_le_card_of_injOn x maps injective
  rw [Nat.card_Ioo, Nat.sub_zero, Finset.card_product] at count
  exact ⟨m, by omega, x, first, last, walk.1, walk.2⟩

end Lax610153Proofs
