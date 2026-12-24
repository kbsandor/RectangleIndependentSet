import Lax610153.CellGrid
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

/-- A finite set of coordinates lies on an increasing integer-indexed
axis. The increasing enumeration is extended by unit steps at both ends. -/
theorem grid_axes (X : Finset ℝ) :
    ∃ f : ℤ → ℝ, StrictMono f ∧ ∀ x ∈ X, ∃ i, f i = x := by
  rcases X.eq_empty_or_nonempty with empty | nonempty
  · subst X
    refine ⟨fun i => i, ?_, by simp⟩
    intro i j hi
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hi
  have pos := Finset.card_pos.mpr nonempty
  let last := X.card - 1
  have prior : last < X.card := by dsimp [last]; omega
  let rank (i : ℤ) : Fin X.card :=
    ⟨min i.toNat last, (min_le_right _ _).trans_lt prior⟩
  let mid := X.orderEmbOfFin rfl
  let left (i : ℤ) : ℝ := min (i : ℝ) 0
  let right (i : ℤ) : ℝ := max ((i : ℝ) - (last : ℝ)) 0
  let axis (i : ℤ) : ℝ := mid (rank i) + left i + right i
  refine ⟨axis, strictMono_int_of_lt_succ ?_, ?_⟩
  · intro i
    have mRank : rank i ≤ rank (i+1) := by
      change min i.toNat last ≤ min (i+1).toNat last
      exact min_le_min (by omega) le_rfl
    have mMid := mid.monotone mRank
    have castSucc : (i : ℝ) < ((i+1 : ℤ) : ℝ) := by
      exact_mod_cast (show i < i+1 by omega)
    have mLeft : left i ≤ left (i+1) := min_le_min castSucc.le le_rfl
    have mRight : right i ≤ right (i+1) := max_le_max (sub_le_sub_right castSucc.le _) le_rfl
    by_cases neg : i < 0
    · have nonpos : i+1 ≤ 0 := by omega
      have step : left i < left (i+1) := by
        simpa only [left, min_eq_left (show (i : ℝ) ≤ 0 by exact_mod_cast neg.le),
          min_eq_left (show ((i+1 : ℤ) : ℝ) ≤ 0 by exact_mod_cast nonpos)] using castSucc
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt mMid step) mRight
    by_cases beforeEnd : i < (last : ℤ)
    · have step : mid (rank i) < mid (rank (i+1)) := by
        apply mid.strictMono
        change min i.toNat last < min (i+1).toNat last
        rw [min_eq_left (show i.toNat ≤ last by omega),
          min_eq_left (show (i+1).toNat ≤ last by omega)]
        omega
      exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le step mLeft) mRight
    · have start : (last : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_of_not_gt beforeEnd)
      have step : right i < right (i+1) := by
        change max ((i : ℝ) - (last : ℝ)) 0 < max (((i+1 : ℤ) : ℝ) - (last : ℝ)) 0
        rw [max_eq_left (sub_nonneg.mpr start),
          max_eq_left (sub_nonneg.mpr (start.trans castSucc.le))]
        exact sub_lt_sub_right castSucc _
      exact add_lt_add_of_le_of_lt (add_le_add mMid mLeft) step
  · intro x hx
    have hit : x ∈ Set.range (X.orderEmbOfFin rfl) := by
      rw [X.range_orderEmbOfFin rfl]
      exact hx
    obtain ⟨j, eq⟩ := Set.mem_range.mp hit
    let i : ℤ := (j.val : ℤ)
    have jle : j.val ≤ last := by
      dsimp [last]
      exact Nat.le_pred_of_lt j.isLt
    have ri : rank i = j := by
      apply Fin.ext
      change min ((j.val : ℤ).toNat) last = j.val
      simpa only [Int.toNat_natCast] using min_eq_left jle
    have li : left i = 0 := by simp [left, i]
    have hi : right i = 0 := by
      apply max_eq_right (sub_nonpos.mpr _)
      change ((j.val : ℤ) : ℝ) ≤ (last : ℝ)
      exact_mod_cast jle
    refine ⟨i, ?_⟩
    simpa only [axis, ri, li, hi, add_zero] using eq

private theorem coordinate_cell {f : ℤ → ℝ} {a b : ℤ}
    (ab : a < b) {x : ℝ} (hx : x ∈ Set.Icc (f a) (f b)) :
    ∃ i ∈ Finset.Ico a b, x ∈ Set.Icc (f i) (f (i+1)) := by
  let H := (Finset.Ico a b).filter fun i => f i ≤ x
  have start : a ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ab⟩, hx.1⟩
  have nonempty : H.Nonempty := ⟨a, start⟩
  let i := H.max' nonempty
  have hi : i ∈ H := H.max'_mem nonempty
  obtain ⟨cell, left⟩ := Finset.mem_filter.mp hi
  have ib := (Finset.mem_Ico.mp cell).2
  refine ⟨i, cell, left, ?_⟩
  by_cases last : i+1 = b
  · exact last.symm ▸ hx.2
  · by_contra! above
    have next : i+1 ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp cell).1; omega, by omega⟩, above.le⟩
    have impossible := H.le_max' (i+1) next
    change i+1 ≤ i at impossible
    omega

/-- An axis-aligned rectangle between four grid lines equals the mosaic
of the corresponding product of two integer intervals. -/
theorem rectangle_mosaic {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b c d : ℤ} (ab : a < b) (cd : c < d) :
    mosaic f g ((Finset.Ico a b).product (Finset.Ico c d)) =
      boxSet ⟨⟨f a, f b⟩, ⟨g c, g d⟩⟩ := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨⟨i,j⟩, site, loc⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp site
    have ix := Finset.mem_Ico.mp hi
    have iy := Finset.mem_Ico.mp hj
    exact ⟨⟨(hf.monotone ix.1).trans loc.1.1, loc.1.2.trans (hf.monotone (by omega))⟩,
      ⟨(hg.monotone iy.1).trans loc.2.1, loc.2.2.trans (hg.monotone (by omega))⟩⟩
  · intro p hp
    obtain ⟨i,hi,px⟩ := coordinate_cell ab hp.1
    obtain ⟨j,hj,py⟩ := coordinate_cell cd hp.2
    exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,px,py⟩

private theorem mosaic_biUnion {ι : Type} (f g : ℤ → ℝ) (I : Finset ι) (F : ι → Finset Site) :
    mosaic f g (I.biUnion F) = ⋃ i ∈ I, mosaic f g (F i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, inBox⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨p, hp, inBox⟩⟩
  · intro hz
    obtain ⟨i, hi, inMosaic⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p, hp, inBox⟩ := Set.mem_iUnion₂.mp inMosaic
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, hi, hp⟩, inBox⟩

/-- Every finite region of proper rectangles can be represented exactly
by a finite mosaic on a common orthogonal grid. -/
theorem region_grid {P : Region} (h : IsRegion P) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site), StrictMono f ∧ StrictMono g ∧ mosaic f g W = P := by
  obtain ⟨n, R, size, eqP⟩ := h
  let endpoints (I : Fin n → Interval ℝ) : Finset ℝ :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have inEnds (I : Fin n → Interval ℝ) (i : Fin n) :
      (I i).lo ∈ endpoints I ∧ (I i).hi ∈ endpoints I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, embedX⟩ := grid_axes (endpoints fun i => (R i).x)
  obtain ⟨g, hg, embedY⟩ := grid_axes (endpoints fun i => (R i).y)
  choose a ha using fun i => embedX _ (inEnds (fun j => (R j).x) i).1
  choose b hb using fun i => embedX _ (inEnds (fun j => (R j).x) i).2
  choose c hc using fun i => embedY _ (inEnds (fun j => (R j).y) i).1
  choose d hd using fun i => embedY _ (inEnds (fun j => (R j).y) i).2
  let cells (i : Fin n) := (Finset.Ico (a i) (b i)).product (Finset.Ico (c i) (d i))
  have one (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have ab : a i < b i := hf.lt_iff_lt.mp (by rw [ha i, hb i]; exact (size i).1)
    have cd : c i < d i := hg.lt_iff_lt.mp (by rw [hc i, hd i]; exact (size i).2)
    change mosaic f g ((Finset.Ico (a i) (b i)).product (Finset.Ico (c i) (d i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg ab cd, ha i, hb i, hc i, hd i]
  refine ⟨f,g,Finset.univ.biUnion cells,hf,hg,?_⟩
  rw [mosaic_biUnion, eqP]
  simp [one]

end Lax610153Proofs
