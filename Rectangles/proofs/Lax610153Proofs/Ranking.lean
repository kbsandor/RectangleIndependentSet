import Lax610153.Ranking

/- Endpoint ranking from RectangleRank.lean, with separate proofs of
distinctness and the bound on the number of ranks. -/

namespace Lax610153Proofs
open Lax610153.Ranking

theorem endKey_lt_startKey_iff (allowTouch : Bool) (hi lo : ℚ) (i j : ℕ) :
    endKey allowTouch hi i < startKey allowTouch lo j ↔ separates allowTouch hi lo := by
  cases allowTouch with
  | false =>
    simp [endKey, startKey, separates, Prod.Lex.toLex_lt_toLex]
  | true =>
    simpa [endKey, startKey, separates, Prod.Lex.toLex_lt_toLex] using
      (le_iff_lt_or_eq : hi ≤ lo ↔ hi < lo ∨ hi = lo).symm

section FiniteRanks

variable {α : Type*} [LinearOrder α]

theorem rank_lt_of_lt {s : Finset α} {a b : α} (ha : a ∈ s) (hab : a < b) :
    rank s a < rank s b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hab⟩
  · intro he
    have hm : a ∈ s.filter (fun x => x < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hm
    exact (lt_irrefl a) (Finset.mem_filter.mp hm).2

theorem rank_lt_iff {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    rank s a < rank s b ↔ a < b := by
  refine ⟨?_, rank_lt_of_lt ha⟩
  intro h
  rcases lt_trichotomy a b with hab | hEq | hba
  · exact hab
  · subst b
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (rank_lt_of_lt hb hba)).elim

end FiniteRanks

theorem rankAxis_end_lt_start {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (i j : Fin n) :
    (rankAxis a p i).hi < (rankAxis a p j).lo ↔ separates a (p i).hi (p j).lo := by
  have he : endKey a (p i).hi i.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hs : startKey a (p j).lo j.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  exact (rank_lt_iff he hs).trans (endKey_lt_startKey_iff _ _ _ _ _)

/-- Strictly positive interval lengths are preserved by ranking. -/
theorem rankAxis_positive {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ)
    (i : Fin n) (h : (p i).lo < (p i).hi) :
    (rankAxis a p i).lo < (rankAxis a p i).hi := by
  have hs : startKey a (p i).lo i.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  apply rank_lt_of_lt hs
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Ranking endpoints independently on the two axes preserves rectangle
disjointness under either tie convention, with strict separation after ranking. -/
theorem rankBox_separated_iff {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) (i j : Fin n) :
    separatedBy (· < ·) (rankBox a R i) (rankBox a R j) ↔
      separatedBy (separates a) (R i) (R j) := by
  simp only [separatedBy, rankBox, rankAxis_end_lt_start]

private def endpointKey {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ)
    (u : Fin n × Bool) : Key :=
  if u.2 then endKey a (p u.1).hi u.1.val else startKey a (p u.1).lo u.1.val

private theorem endpoint_eq_rank {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ)
    (u : Fin n × Bool) : endpoint a p u = rank (axisKeys a p) (endpointKey a p u) := by
  cases h : u.2 <;> simp [endpoint, endpointKey, rankAxis, h]

private theorem endpointKey_mem {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ)
    (u : Fin n × Bool) : endpointKey a p u ∈ axisKeys a p := by
  have himage {f : Fin n → Key} : f u.1 ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩
  cases h : u.2 with
  | false =>
    have hs : startKey a (p u.1).lo u.1.val ∈ axisKeys a p :=
      Finset.mem_union.mpr (Or.inl himage)
    simpa [endpointKey, h] using hs
  | true =>
    have he : endKey a (p u.1).hi u.1.val ∈ axisKeys a p :=
      Finset.mem_union.mpr (Or.inr himage)
    simpa [endpointKey, h] using he

private theorem endpointKey_injective {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    Function.Injective (endpointKey a p) := by
  intro ⟨i, b⟩ ⟨j, c⟩ h
  have hid : i = j := by
    apply Fin.ext
    have h' := congrArg (fun k : Key => (ofLex (ofLex k).2).2) h
    cases b <;> cases c <;> simpa [endpointKey, startKey, endKey] using h'
  have htype : b = c := by
    have h' := congrArg (fun k : Key => (ofLex (ofLex k).2).1) h
    cases a <;> cases b <;> cases c <;>
      first | rfl | simp [endpointKey, startKey, endKey] at h'
  exact Prod.ext hid htype

theorem endpoint_injective {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    Function.Injective (endpoint a p) := by
  intro u v h
  rw [endpoint_eq_rank, endpoint_eq_rank] at h
  apply endpointKey_injective a p
  rcases lt_trichotomy (endpointKey a p u) (endpointKey a p v) with huv | huv | hvu
  · exact (Nat.ne_of_lt (rank_lt_of_lt (endpointKey_mem a p u) huv) h).elim
  · exact huv
  · exact (Nat.ne_of_lt (rank_lt_of_lt (endpointKey_mem a p v) hvu) h.symm).elim

theorem rank_lt_card {α : Type*} [LinearOrder α] {s : Finset α}
    {x : α} (hx : x ∈ s) : rank s x < s.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : x ∈ s.filter (fun y => y < x) := by
    rw [heq]
    exact hx
  exact lt_irrefl x (Finset.mem_filter.mp hmem).2

theorem endpoint_bound {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (u : Fin n × Bool) :
    endpoint a p u < 2 * n := by
  rw [endpoint_eq_rank]
  apply lt_of_lt_of_le (rank_lt_card (endpointKey_mem a p u))
  unfold axisKeys
  refine (Finset.card_union_le _ _).trans ?_
  rw [Nat.two_mul]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by
    simp only [Finset.card_def, Finset.val_univ_fin, Multiset.coe_card, List.length_finRange]
  exact Nat.add_le_add
    (Finset.card_image_le.trans hcard.le)
    (Finset.card_image_le.trans hcard.le)

end Lax610153Proofs
