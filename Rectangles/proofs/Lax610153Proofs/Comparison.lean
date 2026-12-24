import Lax610153.Dissection
import Lax610153Proofs.Contact
import Lax610153Proofs.Finite

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Dissection Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ) (F : Region)
  (D : Descriptions n) (w : Fin n → ℚ)

theorem mem_inside {P : Region} {i : Fin n} :
    i ∈ inside B P ↔ closed (B i) ⊆ interior P := by
  classical
  simp [inside]

theorem inside_mono {P Q : Region} (h : Q ⊆ P) : inside B Q ⊆ inside B P := by
  intro i hi
  exact (mem_inside B).mpr (((mem_inside B).mp hi).trans (interior_mono h))

theorem inside_frame (h : IsFrame B F) : inside B F = univ :=
  eq_univ_of_forall (fun i => (mem_inside B).mpr (h.2 i))

/-- The state and cost pairs have a finite semantic image. This existence
proof does not compute the finite grid of representative descriptions. -/
theorem finite_descriptions : ∃ D : Descriptions n, Enumerates B W F D := by
  classical
  let possible (p : Family n × ℕ) := p.1 ≠ ∅ ∧ ∃ P : Region,
    IsRegion P ∧ P ⊆ F ∧ sides P = p.2 ∧ inside B P = p.1
  refine ⟨(((univ : Family n).powerset ×ˢ range (W+1)).filter possible), ?_⟩
  intro X j
  simp [possible, and_left_comm]

theorem inside_compatible (hb : ∀ i, proper (B i)) {P Q : Region}
    (h : Disjoint (interior P) (interior Q)) :
    Compatible (graph B) (inside B P) (inside B Q) := by
  have sep (i) (hi : i ∈ inside B P) (j) (hj : j ∈ inside B Q) :=
    (closed_disjoint_iff _ _ (hb i) (hb j)).mp
      (h.mono ((mem_inside B).mp hi) ((mem_inside B).mp hj))
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have no := sep i hi i hj
    rcases no with hx | hx | hy | hy
    · exact lt_asymm hx (hb i).1
    · exact lt_asymm hx (hb i).1
    · exact lt_asymm hy (hb i).2
    · exact lt_asymm hy (hb i).2
  · exact fun i hi j hj adj => adj.2 (sep i hi j hj)

theorem node_bounds {P : Region} {S : Family n} (t : Isolates B W P S) :
    IsRegion P ∧ sides P ≤ W := by
  cases t with
  | leaf _ _ disk budget _ _ => exact ⟨disk.1, budget⟩
  | split _ _ _ disk _ _ _ _ budget _ => exact ⟨disk.1, (Nat.le_add_right _ _).trans budget⟩

/-- Drop empty child sets, then identify each remaining child by its
contained set. Disjointness guarantees that this identification is injective. -/
theorem compare_step (hb : ∀ i, proper (B i)) (hw : ∀ i, 0 ≤ w i)
    (enum : Enumerates B W F D) {P : Region} (hp : P ⊆ F)
    (A : Finset Region) (T : Region → Family n)
    (sub : ∀ Q ∈ A, Q ⊆ P) (apart : (A : Set Region).PairwiseDisjoint interior)
    (budget : sides P + (∑ Q ∈ A, sides Q) ≤ W)
    (next : ∀ Q ∈ A, Isolates B W Q (T Q))
    (ih : ∀ Q ∈ A, T Q ⊆ inside B Q ∧
      weight w (T Q) ≤ weight w (solve D W (graph B) w (inside B Q))) :
    A.biUnion T ⊆ inside B P ∧
    weight w (A.biUnion T) ≤ weight w (solve D W (graph B) w (inside B P)) := by
  classical
  refine ⟨biUnion_subset.mpr (fun Q hq => (ih Q hq).1.trans (inside_mono B (sub Q hq))), ?_⟩
  let live := A.filter (fun Q => inside B Q ≠ ∅)
  let C := live.image (inside B)
  have old : live ⊆ A := filter_subset _ _
  have nz {Q} (hq : Q ∈ live) : inside B Q ≠ ∅ := (mem_filter.mp hq).2
  have comp : (A : Set Region).Pairwise (fun Q R => Compatible (graph B) (inside B Q) (inside B R)) :=
    fun _ hq _ hr ne => inside_compatible B hb (apart hq hr ne)
  have inj : Set.InjOn (inside B) live := by
    intro Q hq R hr eq
    by_contra ne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (nz hq)
    exact Finset.disjoint_left.mp (comp (old hq) (old hr) ne).1 hi (eq ▸ hi)
  have descr (Q) (hq : Q ∈ live) : (inside B Q, sides Q) ∈ D := by
    have h := node_bounds B W (next Q (old hq))
    exact (enum _ _).mpr ⟨nz hq, h.2, Q, h.1, (sub Q (old hq)).trans hp, rfl, rfl⟩
  have statesC : C ⊆ states D := by
    intro Y hy
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    exact (mem_states D).mpr ⟨⟨_, descr Q hq⟩, nz hq⟩
  have subC : ∀ Y ∈ C, Y ⊆ inside B P := by
    intro Y hy
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    exact inside_mono B (sub Q (old hq))
  have pairC : (C : Set (Family n)).Pairwise (Compatible (graph B)) := by
    intro Y hy Z hz ne
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨R, hr, rfl⟩ := mem_image.mp hz
    exact comp (old hq) (old hr) (ne_of_apply_ne _ ne)
  have costC : (∑ Y ∈ C, cost D Y) ≤ W := by
    rw [show C = live.image (inside B) from rfl, sum_image inj]
    calc
      _ ≤ ∑ Q ∈ live, sides Q := sum_le_sum (fun Q hq => (cost_minimum D (descr Q hq)).2)
      _ ≤ ∑ Q ∈ A, sides Q := sum_le_sum_of_subset old
      _ ≤ W := (Nat.le_add_left _ _).trans budget
  have disjointT : (A : Set Region).PairwiseDisjoint T :=
    fun _ hq _ hr ne => (comp hq hr ne).1.mono (ih _ hq).1 (ih _ hr).1
  have pay : weight w (A.biUnion T) = ∑ Q ∈ live, weight w (T Q) := by
    unfold weight
    rw [sum_biUnion disjointT]
    symm
    apply sum_subset old
    intro Q hq hd
    have e : inside B Q = ∅ := by
      by_contra ne
      exact hd (mem_filter.mpr ⟨hq, ne⟩)
    have t : T Q = ∅ := subset_empty.mp (e ▸ (ih Q hq).1)
    rw [t, sum_empty]
  apply le_trans _ (compare_children D W (graph B) w hw statesC subC pairC costC)
  rw [pay, show C = live.image (inside B) from rfl, sum_image inj]
  exact sum_le_sum fun Q hq => (ih Q (old hq)).2

/-- Comparison at every node, including an empty state and a leaf
which isolates nothing. No common realization of the DP choices is needed. -/
theorem compare_dissection (hb : ∀ i, proper (B i)) (hw : ∀ i, 0 ≤ w i)
    (enum : Enumerates B W F D) {P : Region} {S : Family n}
    (t : Isolates B W P S) : P ⊆ F → S ⊆ inside B P ∧
    weight w S ≤ weight w (solve D W (graph B) w (inside B P)) := by
  induction t with
  | leaf P S _ _ small within =>
    intro _
    refine ⟨within, ?_⟩
    rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h, weight, sum_empty]
      exact sum_nonneg fun j _ => hw j
    · have e := eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => Finset.card_le_one_iff.mp small hj hi⟩
      exact e.symm ▸ solve_singleton D W (graph B) w (within hi)
  | split P children T _ _ sub _ apart budget next ih =>
    intro hp
    exact compare_step B W F D w hb hw enum hp children T sub apart budget next
      (fun Q hq => ih Q hq ((sub Q hq).trans hp))

end Lax610153Proofs
