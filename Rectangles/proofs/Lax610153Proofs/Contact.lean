import Lax610153.Definitions
import Lax610153Proofs.Ranking

namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.Definitions

private theorem disjoint_Icc_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Disjoint (Set.Icc a₁ a₂) (Set.Icc b₁ b₂) ↔ a₂ < b₁ ∨ b₂ < a₁ := by
  simp only [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff,
    not_le, inf_lt_iff, lt_sup_iff, not_lt_of_ge ha, not_lt_of_ge hb, false_or, or_false]
  exact or_comm

private theorem disjoint_Ioo_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Disjoint (Set.Ioo a₁ a₂) (Set.Ioo b₁ b₂) ↔ a₂ ≤ b₁ ∨ b₂ ≤ a₁ := by
  simp only [Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff,
    not_le_of_gt ha, not_le_of_gt hb, false_or, or_false]
  exact or_comm

theorem occupied_disjoint_iff_of_valid (a : Bool) (A B : Box ℚ)
    (ha : validBox a A) (hb : validBox a B) :
    Disjoint (occupied a A) (occupied a B) ↔ separatedBy (separates a) A B := by
  cases a with
  | false =>
    have hax : (A.x.lo : ℝ) ≤ A.x.hi := Rat.cast_le.mpr ha.1
    have hay : (A.y.lo : ℝ) ≤ A.y.hi := Rat.cast_le.mpr ha.2
    have hbx : (B.x.lo : ℝ) ≤ B.x.hi := Rat.cast_le.mpr hb.1
    have hby : (B.y.lo : ℝ) ≤ B.y.hi := Rat.cast_le.mpr hb.2
    simp only [occupied, separatedBy, separates, Bool.false_eq_true, if_false,
      Set.disjoint_prod, disjoint_Icc_iff hax hbx, disjoint_Icc_iff hay hby,
      Rat.cast_lt, or_assoc]
  | true =>
    have hax : (A.x.lo : ℝ) < A.x.hi := Rat.cast_lt.mpr ha.1
    have hay : (A.y.lo : ℝ) < A.y.hi := Rat.cast_lt.mpr ha.2
    have hbx : (B.x.lo : ℝ) < B.x.hi := Rat.cast_lt.mpr hb.1
    have hby : (B.y.lo : ℝ) < B.y.hi := Rat.cast_lt.mpr hb.2
    simp only [occupied, separatedBy, separates, if_true,
      Set.disjoint_prod, disjoint_Ioo_iff hax hbx, disjoint_Ioo_iff hay hby,
      Rat.cast_le, or_assoc]

theorem validBox_of_proper {α : Type} [LinearOrder α] (a : Bool) {B : Box α}
    (h : proper B) : validBox a B := by
  cases a
  · exact ⟨h.1.le, h.2.le⟩
  · exact h

theorem occupied_disjoint_iff (a : Bool) (A B : Box ℚ) (ha : proper A) (hb : proper B) :
    Disjoint (occupied a A) (occupied a B) ↔ separatedBy (separates a) A B :=
  occupied_disjoint_iff_of_valid a A B (validBox_of_proper a ha) (validBox_of_proper a hb)

theorem closed_disjoint_iff (A B : Box ℕ) (ha : proper A) (hb : proper B) :
    Disjoint (closed A) (closed B) ↔ separatedBy (· < ·) A B := by
  have hax : (A.x.lo : ℝ) ≤ A.x.hi := Nat.cast_le.mpr ha.1.le
  have hay : (A.y.lo : ℝ) ≤ A.y.hi := Nat.cast_le.mpr ha.2.le
  have hbx : (B.x.lo : ℝ) ≤ B.x.hi := Nat.cast_le.mpr hb.1.le
  have hby : (B.y.lo : ℝ) ≤ B.y.hi := Nat.cast_le.mpr hb.2.le
  simp only [closed, separatedBy, Set.disjoint_prod, disjoint_Icc_iff hax hbx,
    disjoint_Icc_iff hay hby, Nat.cast_lt, or_assoc]

theorem rank_proper {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, proper (R i)) (i : Fin n) : proper (rankBox a R i) :=
  ⟨rankAxis_positive a (fun j => (R j).x) i (hR i).1,
   rankAxis_positive a (fun j => (R j).y) i (hR i).2⟩

/-- Starts precede ends at an equal coordinate for closed rectangles. -/
theorem rankAxis_positive_closed {n : ℕ} (p : Fin n → Interval ℚ)
    (i : Fin n) (h : (p i).lo ≤ (p i).hi) :
    (rankAxis false p i).lo < (rankAxis false p i).hi := by
  rcases lt_or_eq_of_le h with lt | eq
  · exact rankAxis_positive false p i lt
  have hs : startKey false (p i).lo i.val ∈ axisKeys false p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  apply rank_lt_of_lt hs
  simp [startKey, endKey, eq, Prod.Lex.toLex_lt_toLex]

theorem rank_proper_of_valid {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, validBox a (R i)) (i : Fin n) : proper (rankBox a R i) := by
  cases a
  · exact ⟨rankAxis_positive_closed (fun j => (R j).x) i (hR i).1,
      rankAxis_positive_closed (fun j => (R j).y) i (hR i).2⟩
  · exact rank_proper true R hR i

theorem independent_iff_of_valid {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, validBox a (R i)) (S : Family n) :
    Independent a R S ↔ (graph (rankBox a R)).IsIndepSet S := by
  constructor
  · intro h i hi j hj ne adj
    exact adj.2 ((rankBox_separated_iff a R i j).mpr
      ((occupied_disjoint_iff_of_valid a _ _ (hR i) (hR j)).mp (h hi hj ne)))
  · intro h i hi j hj ne
    apply (occupied_disjoint_iff_of_valid a _ _ (hR i) (hR j)).mpr
    apply (rankBox_separated_iff a R i j).mp
    by_contra hsep
    exact h hi hj ne ⟨ne, hsep⟩

theorem independent_iff {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, proper (R i)) (S : Family n) :
    Independent a R S ↔ (graph (rankBox a R)).IsIndepSet S :=
  independent_iff_of_valid a R (fun i => validBox_of_proper a (hR i)) S

end Lax610153Proofs
