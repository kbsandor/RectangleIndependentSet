import Lax610153.AxisWindows
import Mathlib.Data.Prod.Lex

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.AxisWindows
open scoped Classical

/-- At the last relevant endpoint, the on-line or just-after state agrees
with the original on-line state on every relevant index. For simultaneous
endpoints the just-after state takes priority, provided it is before the
original line. -/
theorem active_endpoint {n : ℕ} (V : Family n) (lo hi : Fin n → ℝ) (x : ℝ)
    (relevant : Fin n → Prop) (someLow : ∃ j ∈ V, relevant j ∧ lo j ≤ x) :
    ∃ j ∈ V, ∃ after : Bool, relevant j ∧
      ∀ k, relevant k →
        (k ∈ active V lo hi x false ↔
          k ∈ active V lo hi (if after then hi j else lo j) after) := by
  let time (e : Fin n × Bool) := if e.2 then hi e.1 else lo e.1
  let E := (V.product (Finset.univ : Finset Bool)).filter
    (fun e => relevant e.1 ∧ if e.2 then time e < x else time e ≤ x)
  let rank (e : Fin n × Bool) : ℝ ×ₗ Bool := toLex (time e,e.2)
  have low_mem (k : Fin n) (hk : k ∈ V) (rel : relevant k) (le : lo k ≤ x) :
      (k,false) ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩,rel,le⟩
  have high_mem (k : Fin n) (hk : k ∈ V) (rel : relevant k) (lt : hi k < x) :
      (k,true) ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩,rel,lt⟩
  obtain ⟨k,hk,rel,low⟩ := someLow
  obtain ⟨⟨j,after⟩,last,maximum⟩ :=
    Finset.exists_max_image E rank ⟨(k,false),low_mem k hk rel low⟩
  obtain ⟨whereLast,lastRel,lastTime⟩ := Finset.mem_filter.mp last
  let y := time (j,after)
  have y_le : y ≤ x := by
    cases after
    · exact lastTime
    · exact (show y < x from lastTime).le
  refine ⟨j,(Finset.mem_product.mp whereLast).1,after,lastRel,?_⟩
  intro i iRel
  by_cases hv : i ∈ V
  · have loAgree : lo i ≤ x ↔ lo i ≤ y := by
      refine ⟨fun le => ?_, fun le => le.trans y_le⟩
      exact (Prod.Lex.toLex_le_toLex'.mp (maximum _ (low_mem i hv iRel le))).1
    have hiAgree : x ≤ hi i ↔ if after then y < hi i else y ≤ hi i := by
      constructor
      · intro le
        cases after
        · exact y_le.trans le
        · exact (show y < x from lastTime).trans_le le
      · intro now
        by_contra no
        have bound : hi i ≤ y ∧ (hi i = y → true ≤ after) :=
          Prod.Lex.toLex_le_toLex'.mp (maximum _ (high_mem i hv iRel (lt_of_not_ge no)))
        cases after
        · have equal : hi i = y := le_antisymm bound.1 now
          exact (show ¬ true ≤ false by decide) (bound.2 equal)
        · exact (not_lt_of_ge bound.1) now
    simpa only [active, Finset.mem_filter, hv, true_and, Bool.false_eq_true, if_false, y, time] using
      and_congr loAgree hiAgree
  · simp [active,hv]

/-- A positive-size window is already consecutive at a side event of a
shell lying in its own key interval. -/
theorem window_event {n : ℕ} {V : Family n} {key lo hi : Fin n → ℝ} {t : ℕ}
    (ht : 0 < t) {W : Family n} (h : window V key lo hi t W) :
    ∃ j ∈ V, ∃ after : Bool, straddles key W j ∧
      consecutive (active V lo hi (if after then hi j else lo j) after) key W := by
  obtain ⟨card,x,atX⟩ := h
  have member (i : Fin n) (hiW : i ∈ W) : straddles key W i :=
    ⟨i,hiW,i,hiW,le_rfl,le_rfl⟩
  obtain ⟨i, hiW⟩ := Finset.card_pos.mp (card.symm ▸ ht)
  have hit := Finset.mem_filter.mp (atX.1 hiW)
  obtain ⟨j,hj,after,straddlesJ,agree⟩ :=
    active_endpoint V lo hi x (straddles key W) ⟨i,hit.1,member i hiW,hit.2.1⟩
  refine ⟨j,hj,after,straddlesJ,?_⟩
  refine ⟨fun i hiW => (agree i (member i hiW)).mp (atX.1 hiW),?_⟩
  intro l hl u hu k hk low high
  exact atX.2 l hl u hu k ((agree k ⟨l,hl,u,hu,low,high⟩).mpr hk) low high

end Lax610153Proofs
