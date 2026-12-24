import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic

namespace Lax610153Proofs

private def Bounds (P : Finset (ℝ × ℝ)) (l r b t : ℝ) : Prop :=
  ∀ p ∈ P, p.1 ∈ Set.Ioo l r ∧ p.2 ∈ Set.Ioo b t

private def Ordered (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

private def Merged {ι κ : Type} (A : Finset ι) (B : Finset κ)
    (x u : ι → ℝ) (y v : κ → ℝ) (l r b t : ℝ) : Prop :=
  ∃ P : Finset (ℝ × ℝ), Bounds P l r b t ∧ Ordered P ∧
    (∀ i ∈ A, ∃ p ∈ P, p.1 = x i ∧ u i < p.2) ∧
    (∀ j ∈ B, ∃ p ∈ P, p.2 = y j ∧ v j < p.1) ∧
      (∀ i ∈ A, ∀ j ∈ B, (x i, y j) ∉ P) ∧ P.card = A.card + B.card

private theorem least_arm {ι : Type} {A : Finset ι} (h : A.Nonempty) (x : ι → ℝ) :
    ∃ i ∈ A, ∀ k ∈ A, x i ≤ x k := by
  classical
  have h' : (A.image x).Nonempty := h.image x
  obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ h')
  refine ⟨i, hi, fun k hk => ?_⟩
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)

private theorem next_coord {ι : Type} (A : Finset ι) (x : ι → ℝ) {a c : ℝ}
    (hc : a < c) (h : ∀ i ∈ A, a < x i) :
    ∃ z : ℝ, a < z ∧ z < c ∧ ∀ i ∈ A, z < x i := by
  classical
  let S := insert c (A.image x)
  have hc' : c ∈ S := Finset.mem_insert_self _ _
  let m := S.min' ⟨c, hc'⟩
  have hm : a < m := by
    have mem : m ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp mem with eq | ha
    · exact eq.symm ▸ hc
    · obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp ha
      exact eq ▸ h i hi
  obtain ⟨z, az, zm⟩ := exists_between hm
  refine ⟨z, az, zm.trans_le (Finset.min'_le _ _ hc'), fun i hi => ?_⟩
  exact zm.trans_le (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)))

private theorem prepend {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} {l r b t : ℝ}
    [DecidableEq (ℝ × ℝ)] (hp : p.1 ∈ Set.Ioo l r ∧ p.2 ∈ Set.Ioo b t)
    (inside : Bounds P p.1 r p.2 t) (order : Ordered P) :
    Bounds (insert p P) l r b t ∧ Ordered (insert p P) ∧ p ∉ P := by
  refine ⟨?_, ?_, fun hm => (lt_irrefl _ (inside _ hm).1.1)⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    · obtain ⟨x, y⟩ := inside q hq
      exact ⟨⟨hp.1.1.trans x.1, x.2⟩, ⟨hp.2.1.trans y.1, y.2⟩⟩
  · intro q hq s hs ne
    rcases Finset.mem_insert.mp hq with qe | qP
    · subst q
      rcases Finset.mem_insert.mp hs with se | sP
      · exact (ne se.symm).elim
      · exact Or.inl ⟨(inside _ sP).1.1, (inside _ sP).2.1⟩
    · rcases Finset.mem_insert.mp hs with se | sP
      · subst s
        exact Or.inr ⟨(inside _ qP).1.1, (inside _ qP).2.1⟩
      · exact order _ qP _ sP ne

/-- Disjoint perpendicular arms can be swept in strictly increasing order
of both coordinates, with one point beyond the tip of each arm. -/
theorem merge_arms {ι κ : Type} (A : Finset ι) (B : Finset κ) (x u : ι → ℝ) (y v : κ → ℝ)
    {l r b t : ℝ} (lr : l < r) (bt : b < t)
    (hx : ∀ i ∈ A, x i ∈ Set.Ioo l r ∧ u i < t)
    (hy : ∀ j ∈ B, y j ∈ Set.Ioo b t ∧ v j < r)
    (ix : Set.InjOn x A) (iy : Set.InjOn y B)
    (sep : ∀ i ∈ A, ∀ j ∈ B, u i < y j ∨ v j < x i) :
    ∃ P : Finset (ℝ × ℝ), (∀ p ∈ P, p.1 ∈ Set.Ioo l r ∧ p.2 ∈ Set.Ioo b t) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) ∧
      (∀ i ∈ A, ∃ p ∈ P, p.1 = x i ∧ u i < p.2) ∧
      (∀ j ∈ B, ∃ p ∈ P, p.2 = y j ∧ v j < p.1) ∧
      (∀ i ∈ A, ∀ j ∈ B, (x i, y j) ∉ P) ∧ P.card = A.card + B.card := by
  classical
  suffices solve : ∀ (n : ℕ) (A : Finset ι) (B : Finset κ) (l b : ℝ),
      A.card + B.card = n → l < r → b < t →
      (∀ i ∈ A, x i ∈ Set.Ioo l r ∧ u i < t) →
      (∀ j ∈ B, y j ∈ Set.Ioo b t ∧ v j < r) →
      Set.InjOn x A → Set.InjOn y B →
      (∀ i ∈ A, ∀ j ∈ B, u i < y j ∨ v j < x i) → Merged A B x u y v l r b t from
    solve _ A B l b rfl lr bt hx hy ix iy sep
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A B l b hn lr bt hx hy ix iy sep
    have takeA (i : ι) (hi : i ∈ A) (least : ∀ k ∈ A, x i ≤ x k)
        (clear : ∀ j ∈ B, u i < y j) : Merged A B x u y v l r b t := by
      obtain ⟨s, above, st, below⟩ := next_coord B y
        (max_lt bt (hx i hi).2) (fun j hj => max_lt (hy j hj).1.1 (clear j hj))
      have bs := (le_max_left b (u i)).trans_lt above
      have us := (le_max_right b (u i)).trans_lt above
      have count := Finset.card_erase_add_one hi
      have erase : ∀ k ∈ A.erase i, k ∈ A := fun _ hk => (Finset.mem_erase.mp hk).2
      have nx : ∀ k ∈ A.erase i, x k ∈ Set.Ioo (x i) r ∧ u k < t := by
        intro k hk
        have ha := erase k hk
        have strict : x i < x k := lt_of_le_of_ne (least k ha)
          (fun eq => (Finset.mem_erase.mp hk).1 (ix hi ha eq).symm)
        exact ⟨⟨strict, (hx k ha).1.2⟩, (hx k ha).2⟩
      have ny : ∀ j ∈ B, y j ∈ Set.Ioo s t ∧ v j < r :=
        fun j hj => ⟨⟨below j hj, (hy j hj).1.2⟩, (hy j hj).2⟩
      obtain ⟨P, inside, order, acover, bcover, distinct, size⟩ :=
        ih ((A.erase i).card + B.card) (by omega) (A.erase i) B (x i) s rfl
          (hx i hi).1.2 st nx ny (ix.mono erase) iy (fun k hk => sep k (erase k hk))
      let p : ℝ × ℝ := (x i, s)
      obtain ⟨fit, ordered, absent⟩ := prepend (p := p) ⟨(hx i hi).1, bs, st⟩ inside order
      refine ⟨insert p P, fit, ordered, ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases eq : k = i
        · subst k
          exact ⟨p, Finset.mem_insert_self _ _, rfl, us⟩
        · obtain ⟨q, hq, rest⟩ := acover k (Finset.mem_erase.mpr ⟨eq, hk⟩)
          exact ⟨q, Finset.mem_insert_of_mem hq, rest⟩
      · intro j hj
        obtain ⟨q, hq, rest⟩ := bcover j hj
        exact ⟨q, Finset.mem_insert_of_mem hq, rest⟩
      · intro k hk j hj hit
        rcases Finset.mem_insert.mp hit with same | later
        · exact (below j hj).ne' (congrArg Prod.snd same)
        by_cases eq : k = i
        · subst k
          exact lt_irrefl _ (inside _ later).1.1
        exact distinct k (Finset.mem_erase.mpr ⟨eq,hk⟩) j hj later
      · rw [Finset.card_insert_of_notMem absent]
        omega
    have takeB (j : κ) (hj : j ∈ B) (least : ∀ k ∈ B, y j ≤ y k)
        (clear : ∀ i ∈ A, v j < x i) : Merged A B x u y v l r b t := by
      obtain ⟨s, above, sr, below⟩ := next_coord A x
        (max_lt lr (hy j hj).2) (fun i hi => max_lt (hx i hi).1.1 (clear i hi))
      have ls := (le_max_left l (v j)).trans_lt above
      have vs := (le_max_right l (v j)).trans_lt above
      have count := Finset.card_erase_add_one hj
      have erase : ∀ k ∈ B.erase j, k ∈ B := fun _ hk => (Finset.mem_erase.mp hk).2
      have nx : ∀ i ∈ A, x i ∈ Set.Ioo s r ∧ u i < t :=
        fun i hi => ⟨⟨below i hi, (hx i hi).1.2⟩, (hx i hi).2⟩
      have ny : ∀ k ∈ B.erase j, y k ∈ Set.Ioo (y j) t ∧ v k < r := by
        intro k hk
        have hb := erase k hk
        have strict : y j < y k := lt_of_le_of_ne (least k hb)
          (fun eq => (Finset.mem_erase.mp hk).1 (iy hj hb eq).symm)
        exact ⟨⟨strict, (hy k hb).1.2⟩, (hy k hb).2⟩
      obtain ⟨P, inside, order, acover, bcover, distinct, size⟩ :=
        ih (A.card + (B.erase j).card) (by omega) A (B.erase j) s (y j) rfl
          sr (hy j hj).1.2 nx ny ix (iy.mono erase) (fun i hi k hk => sep i hi k (erase k hk))
      let p : ℝ × ℝ := (s, y j)
      obtain ⟨fit, ordered, absent⟩ := prepend (p := p) ⟨⟨ls, sr⟩, (hy j hj).1⟩ inside order
      refine ⟨insert p P, fit, ordered, ?_, ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨q, hq, rest⟩ := acover i hi
        exact ⟨q, Finset.mem_insert_of_mem hq, rest⟩
      · intro k hk
        by_cases eq : k = j
        · subst k
          exact ⟨p, Finset.mem_insert_self _ _, rfl, vs⟩
        · obtain ⟨q, hq, rest⟩ := bcover k (Finset.mem_erase.mpr ⟨eq, hk⟩)
          exact ⟨q, Finset.mem_insert_of_mem hq, rest⟩
      · intro i hi k hk hit
        rcases Finset.mem_insert.mp hit with same | later
        · exact (below i hi).ne' (congrArg Prod.fst same)
        by_cases eq : k = j
        · subst k
          exact lt_irrefl _ (inside _ later).2.1
        exact distinct i hi k (Finset.mem_erase.mpr ⟨eq,hk⟩) later
      · rw [Finset.card_insert_of_notMem absent]
        omega
    by_cases ha : A.Nonempty
    · obtain ⟨i, hi, imin⟩ := least_arm ha x
      by_cases hb : B.Nonempty
      · obtain ⟨j, hj, jmin⟩ := least_arm hb y
        by_cases short : u i < y j
        · exact takeA i hi imin (fun k hk => short.trans_le (jmin k hk))
        · exact takeB j hj jmin (fun k hk => ((sep i hi j hj).resolve_left short).trans_le (imin k hk))
      · exact takeA i hi imin (fun j hj => (hb ⟨j, hj⟩).elim)
    · by_cases hb : B.Nonempty
      · obtain ⟨j, hj, jmin⟩ := least_arm hb y
        exact takeB j hj jmin (fun i hi => (ha ⟨i, hi⟩).elim)
      · have ae := Finset.not_nonempty_iff_eq_empty.mp ha
        have be := Finset.not_nonempty_iff_eq_empty.mp hb
        subst A B
        exact ⟨∅, by simp [Bounds], by simp [Ordered], by simp, by simp, by simp, by simp⟩

end Lax610153Proofs
