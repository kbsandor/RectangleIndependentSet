import Lax610153.AxisWindows

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.AxisWindows
open scoped Classical

private theorem equal_comparable_cards {α : Type} {L R : Finset α}
    (size : L.card = R.card) (compare : L ⊆ R ∨ R ⊆ L) : L = R := by
  rcases compare with lr | rl
  · exact Finset.eq_of_subset_of_card_le lr size.ge
  · exact (Finset.eq_of_subset_of_card_le rl size.le).symm

/-- Consecutive windows that straddle the same key are determined by their
size and the count strictly before that key. Weak between inequalities
include tied keys in the same window. -/
theorem window_offset {n : ℕ} {A W U : Family n} {key : Fin n → ℝ} {k : Fin n}
    (hW : consecutive A key W) (hU : consecutive A key U)
    (sW : straddles key W k) (sU : straddles key U k)
    (hc : W.card = U.card) (he : earlier key W k = earlier key U k) : W = U := by
  obtain ⟨wL, hwL, wR, hwR, wBefore, wAfter⟩ := sW
  obtain ⟨uL, huL, uR, huR, uBefore, uAfter⟩ := sU
  let L (F : Family n) := F.filter (fun i => key i < key k)
  let R (F : Family n) := F.filter (fun i => ¬ key i < key k)
  have leftComparable : L W ⊆ L U ∨ L U ⊆ L W := by
    by_cases sub : L W ⊆ L U
    · exact Or.inl sub
    · right
      obtain ⟨i, hi, outside⟩ := Finset.not_subset.mp sub
      have ⟨iw, ik⟩ := Finset.mem_filter.mp hi
      intro j hj
      have ⟨ju, jk⟩ := Finset.mem_filter.mp hj
      have ij : key i < key j := by
        apply lt_of_not_ge
        intro ji
        have iu := hU.2 j ju uR huR i (hW.1 iw) ji (ik.le.trans uAfter)
        exact outside (Finset.mem_filter.mpr ⟨iu,ik⟩)
      have jw := hW.2 i iw wR hwR j (hU.1 ju) ij.le (jk.le.trans wAfter)
      exact Finset.mem_filter.mpr ⟨jw,jk⟩
  have rightComparable : R W ⊆ R U ∨ R U ⊆ R W := by
    by_cases sub : R W ⊆ R U
    · exact Or.inl sub
    · right
      obtain ⟨i, hi, outside⟩ := Finset.not_subset.mp sub
      have ⟨iw, ik⟩ := Finset.mem_filter.mp hi
      intro j hj
      have ⟨ju, jk⟩ := Finset.mem_filter.mp hj
      have ji : key j < key i := by
        apply lt_of_not_ge
        intro ij
        have iu := hU.2 uL huL j ju i (hW.1 iw) (uBefore.trans (le_of_not_gt ik)) ij
        exact outside (Finset.mem_filter.mpr ⟨iu,ik⟩)
      have jw := hW.2 wL hwL i iw j (hU.1 ju) (wBefore.trans (le_of_not_gt jk)) ji.le
      exact Finset.mem_filter.mpr ⟨jw,jk⟩
  have leftCard : (L W).card = (L U).card := he
  have rightCard : (R W).card = (R U).card := by
    have w : (L W).card + (R W).card = W.card := Finset.card_filter_add_card_filter_not ..
    have u : (L U).card + (R U).card = U.card := Finset.card_filter_add_card_filter_not ..
    omega
  have leftEq := equal_comparable_cards leftCard leftComparable
  have rightEq := equal_comparable_cards rightCard rightComparable
  ext i
  by_cases before : key i < key k
  · simpa [L, before] using (Finset.ext_iff.mp leftEq i)
  · simpa [R, le_of_not_gt before] using (Finset.ext_iff.mp rightEq i)

/-- A window straddling a key has at least one entry at or after it. -/
theorem offset_lt {n : ℕ} {W : Family n} {key : Fin n → ℝ} {k : Fin n}
    (hs : straddles key W k) : earlier key W k < W.card := by
  obtain ⟨_, _, j, hj, _, after⟩ := hs
  let R := W.filter (fun i => ¬ key i < key k)
  have pos : 0 < R.card :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, not_lt_of_ge after⟩⟩
  have total : earlier key W k + R.card = W.card := Finset.card_filter_add_card_filter_not ..
  omega

end Lax610153Proofs
