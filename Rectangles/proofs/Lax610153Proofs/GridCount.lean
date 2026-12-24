import Lax610153.TriangleGrid

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.TriangleGrid

private theorem disjoint_link_tags {F G : Finset Site} {i j : Fin 3} (different : i ≠ j) :
    Disjoint (F ×ˢ {i}) (G ×ˢ {j}) := by
  apply Finset.disjoint_left.mpr
  intro p hi hj
  have first := Finset.mem_singleton.mp (Finset.mem_product.mp hi).2
  have second := Finset.mem_singleton.mp (Finset.mem_product.mp hj).2
  exact different (first.symm.trans second)

/-- The three link directions are disjoint. Counting their products gives
one fewer link than the total number of faces and board sites. -/
theorem grid_count {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (links a b).card + 1 = (faces a b).card + (board a b).card := by
  let D : Finset Link := (Finset.Icc 0 a ×ˢ Finset.Icc 0 b) ×ˢ {0}
  let V : Finset Link := (Finset.Icc 1 a ×ˢ Finset.Icc 0 b) ×ˢ {1}
  let H : Finset Link := (Finset.Icc 0 a ×ˢ Finset.Icc 1 b) ×ˢ {2}
  have dv : Disjoint D V := disjoint_link_tags (by decide)
  have dh : Disjoint D H := disjoint_link_tags (by decide)
  have vh : Disjoint V H := disjoint_link_tags (by decide)
  have union : Disjoint (D ∪ V) H := Finset.disjoint_left.mpr (fun _ h hi =>
    (Finset.mem_union.mp h).elim (fun hd => Finset.disjoint_left.mp dh hd hi)
      (fun hv => Finset.disjoint_left.mp vh hv hi))
  have linksCard : (links a b).card = D.card + V.card + H.card := by
    change ((D ∪ V) ∪ H).card = _
    rw [Finset.card_union_of_disjoint union, Finset.card_union_of_disjoint dv]
  have countA0 : ((Finset.Icc (0 : ℤ) a).card : ℤ) = a+1 := by
    simpa only [sub_zero] using Int.card_Icc_of_le (a := 0) (b := a) (by omega)
  have countB0 : ((Finset.Icc (0 : ℤ) b).card : ℤ) = b+1 := by
    simpa only [sub_zero] using Int.card_Icc_of_le (a := 0) (b := b) (by omega)
  have countA1 : ((Finset.Icc (1 : ℤ) a).card : ℤ) = a := by
    simpa only [add_sub_cancel_right] using Int.card_Icc_of_le (a := 1) (b := a) (by omega)
  have countB1 : ((Finset.Icc (1 : ℤ) b).card : ℤ) = b := by
    simpa only [add_sub_cancel_right] using Int.card_Icc_of_le (a := 1) (b := b) (by omega)
  have asInt : ((links a b).card : ℤ) + 1 =
      ((faces a b).card : ℤ) + ((board a b).card : ℤ) := by
    rw [linksCard]
    simp only [D, V, H, faces, board, Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_univ, Fintype.card_bool, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      countA0, countB0, countA1, countB1]
    ring
  exact_mod_cast asInt

/-- The seam is a valid link from an exterior site to its board neighbor. -/
theorem seam_link {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    seam ∈ links a b ∧ seam.1 ∉ board a b ∧ otherEnd seam = (1,1) := by
  have aOne : 1 ≤ a := by omega
  simp [seam, links, board, otherEnd, north, Finset.mem_product, aOne, hb.le]

end Lax610153Proofs
