import Lax610153.DynamicProgram

namespace Lax610153Proofs

open Finset Lax610153.Definitions Lax610153.DynamicProgram

private theorem best_key_injective {n : ℕ} (w : Fin n → ℚ) :
    Function.Injective (key w) := by
  intro a b eq
  have same := congrArg (fun k => (ofLex k).2.toFinset) eq
  simpa [key] using same

private theorem best_key_spec {n : ℕ} (w : Fin n → ℚ) {F : Finset (Family n)} (h : F.Nonempty) :
    best w F ∈ F ∧ ∀ S ∈ F, key w S ≤ key w (best w F) := by
  have found := Finset.max'_mem (F.image (key w)) (h.image _)
  obtain ⟨T, ht, value⟩ := Finset.mem_image.mp found
  have chosen : best w F = T := by
    rw [best, dif_pos h, ← value]
    simp [key]
  rw [chosen]
  exact ⟨ht, fun S hs => value ▸ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs))⟩

theorem best_singleton {n : ℕ} (w : Fin n → ℚ) (a : Family n) :
    best w {a} = a :=
  Finset.mem_singleton.mp (best_key_spec w (Finset.singleton_nonempty a)).1

theorem best_insert_nonempty {n : ℕ} (w : Fin n → ℚ) {F : Finset (Family n)}
    (h : F.Nonempty) (a : Family n) :
    best w (insert a F) = if key w (best w F) < key w a then a else best w F := by
  have current := best_key_spec w h
  have inserted := best_key_spec w (Finset.insert_nonempty a F)
  split
  · rename_i better
    apply best_key_injective w
    refine le_antisymm ?_ (inserted.2 a (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp inserted.1 with eq | old
    · rw [eq]
    · exact (current.2 _ old).trans better.le
  · rename_i notBetter
    apply best_key_injective w
    refine le_antisymm ?_ (inserted.2 _ (Finset.mem_insert_of_mem current.1))
    rcases Finset.mem_insert.mp inserted.1 with eq | old
    · rw [eq]
      exact le_of_not_gt notBetter
    · exact current.2 _ old

private def orderWitness {α : Type*} [LT α] (p q : α → Prop) : Prop :=
  ∃ j, (∀ i, i < j → (p i ↔ q i)) ∧
    ((q j ∧ ¬ p j ∧ ¬ ∃ i, p i ∧ j < i) ∨
      (p j ∧ ¬ q j ∧ ∃ i, q i ∧ j < i))

private theorem lex_witness {α : Type*} [LinearOrder α] {l r : List α}
    (lt : List.Lex (· < ·) l r) (sl : l.Pairwise (· < ·)) (sr : r.Pairwise (· < ·)) :
    orderWitness (· ∈ l) (· ∈ r) := by
  induction lt with
  | @nil b tail =>
    have later := (List.pairwise_cons.mp sr).1
    refine ⟨b, ?_, Or.inl ⟨by simp, by simp, by simp⟩⟩
    intro i hi
    refine ⟨by simp, ?_⟩
    intro mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (lt_irrefl _ hi).elim
    · exact (lt_asymm hi (later _ mem)).elim
  | @rel a l b r ab =>
    have laterL := (List.pairwise_cons.mp sl).1
    have laterR := (List.pairwise_cons.mp sr).1
    have belowL {i : α} (lt : i < a) (mem : i ∈ a :: l) : False := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact lt_irrefl _ lt
      · exact lt_asymm lt (laterL _ mem)
    have belowR {i : α} (lt : i < b) (mem : i ∈ b :: r) : False := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact lt_irrefl _ lt
      · exact lt_asymm lt (laterR _ mem)
    refine ⟨a, fun i hi => ⟨fun hl => (belowL hi hl).elim, fun hr => (belowR (hi.trans ab) hr).elim⟩,
      Or.inr ⟨by simp, belowR ab, b, by simp, ab⟩⟩
  | @cons a l r lt ih =>
    obtain ⟨laterL, tailL⟩ := List.pairwise_cons.mp sl
    obtain ⟨laterR, tailR⟩ := List.pairwise_cons.mp sr
    obtain ⟨j, agree, first⟩ := ih tailL tailR
    have above : a < j := first.elim (fun h => laterR j h.1) (fun h => laterL j h.1)
    refine ⟨j, fun i hi => ?_, ?_⟩
    · simpa only [List.mem_cons] using
        (or_congr Iff.rfl (agree i hi) : (i = a ∨ i ∈ l) ↔ (i = a ∨ i ∈ r))
    · have ne : j ≠ a := ne_of_gt above
      rcases first with ⟨mem, notMem, last⟩ | ⟨mem, notMem, i, hi, gt⟩
      · refine Or.inl ⟨List.mem_cons_of_mem _ mem, ?_, ?_⟩
        · simpa only [List.mem_cons, ne, false_or] using notMem
        · rintro ⟨i, hi, gt⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact lt_asymm above gt
          · exact last ⟨i,hi,gt⟩
      · refine Or.inr ⟨List.mem_cons_of_mem _ mem, ?_, i, List.mem_cons_of_mem _ hi, gt⟩
        simpa only [List.mem_cons, ne, false_or] using notMem

private theorem witness_disagrees {α : Type*} {p q : α → Prop} {j : α} [LT α]
    (side : (q j ∧ ¬ p j ∧ ¬ ∃ i, p i ∧ j < i) ∨ (p j ∧ ¬ q j ∧ ∃ i, q i ∧ j < i)) :
    ¬ (p j ↔ q j) := by
  intro eq
  rcases side with h | h
  · exact h.2.1 (eq.mpr h.1)
  · exact h.2.1 (eq.mp h.1)

private theorem witnesses_asymm {α : Type*} [LinearOrder α] {p q : α → Prop}
    (left : orderWitness p q) (right : orderWitness q p) : False := by
  obtain ⟨a, agreeA, splitA⟩ := left
  obtain ⟨b, agreeB, splitB⟩ := right
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact witness_disagrees splitA (agreeB a lt).symm
  · rcases splitA with ha | ha <;> rcases splitB with hb | hb
    · exact ha.2.1 hb.1
    · exact ha.2.2 hb.2.2
    · exact hb.2.2 ha.2.2
    · exact ha.2.1 hb.1
  · exact witness_disagrees splitB (agreeA b gt).symm

/-- The least element of the symmetric difference decides the lexicographic
order, with a separate case when one sorted list has run out of elements. -/
theorem sorted_lt_iff {n : ℕ} (s t : Family n) :
    s.sort (· ≤ ·) < t.sort (· ≤ ·) ↔
      ∃ j, (∀ i, i < j → (i ∈ s ↔ i ∈ t)) ∧
        ((j ∈ t ∧ j ∉ s ∧ ¬ ∃ i ∈ s, j < i) ∨
          (j ∈ s ∧ j ∉ t ∧ ∃ i ∈ t, j < i)) := by
  have sortedS := s.sortedLT_sort.pairwise
  have sortedT := t.sortedLT_sort.pairwise
  let l := s.sort (· ≤ ·)
  let r := t.sort (· ≤ ·)
  have test : l < r ↔ orderWitness (· ∈ l) (· ∈ r) := by
    refine ⟨fun lt => lex_witness lt sortedS sortedT, ?_⟩
    intro first
    rcases lt_trichotomy l r with lr | eq | rl
    · exact lr
    · obtain ⟨j, _, side⟩ := first
      exact (witness_disagrees side (by rw [eq])).elim
    · exact (witnesses_asymm first (lex_witness rl sortedT sortedS)).elim
  simpa only [orderWitness, l, r, Finset.mem_sort] using test

end Lax610153Proofs
