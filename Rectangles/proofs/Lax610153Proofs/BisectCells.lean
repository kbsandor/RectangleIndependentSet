import Lax610153.GridIndex

/-!
# Bisecting finite grid cells while bounding the introduced axes
-/

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex
open scoped Classical

private structure CellBox where
  left : ℤ
  right : ℤ
  bottom : ℤ
  top : ℤ

private def inCellBox (B : CellBox) (p : Site) : Prop :=
  B.left ≤ p.1 ∧ p.1 < B.right ∧ B.bottom ≤ p.2 ∧ p.2 < B.top

private noncomputable def boxCells (W : Finset Site) (B : CellBox) : Finset Site :=
  W.filter (inCellBox B)

private def axesAdded (W A : Finset Site) (X Y : Finset ℤ) : Prop :=
  (∀ p, hor A p → hor W p ∨ p.2 ∈ Y) ∧ (∀ p, ver A p → ver W p ∨ p.1 ∈ X)

private theorem filter_axes (W : Finset Site) (test : Site → Prop) [DecidablePred test]
    (X Y : Finset ℤ)
    (alongHor : ∀ p, p.2 ∉ Y → (test p ↔ test (p.1, p.2 - 1)))
    (alongVer : ∀ p, p.1 ∉ X → (test p ↔ test (p.1 - 1, p.2))) :
    axesAdded W (W.filter test) X Y := by
  constructor
  · intro p changeEdge
    by_cases axis : p.2 ∈ Y
    · exact Or.inr axis
    · refine Or.inl fun agree => changeEdge ?_
      simpa only [Finset.mem_filter] using and_congr agree (alongHor p axis)
  · intro p changeEdge
    by_cases axis : p.1 ∈ X
    · exact Or.inr axis
    · refine Or.inl fun agree => changeEdge ?_
      simpa only [Finset.mem_filter] using and_congr agree (alongVer p axis)

private theorem box_axes (W : Finset Site) (B : CellBox) :
    axesAdded W (boxCells W B) {B.left, B.right} {B.bottom, B.top} := by
  apply filter_axes
  · intro p missing
    simp only [Finset.mem_insert, Finset.mem_singleton] at missing
    simp only [inCellBox]
    omega
  · intro p missing
    simp only [Finset.mem_insert, Finset.mem_singleton] at missing
    simp only [inCellBox]
    omega

private def cutCoordinate (vertical : Bool) (p : Site) : ℤ :=
  if vertical then p.1 else p.2

private def beforeCut (vertical : Bool) (cut : ℤ) (p : Site) : Prop :=
  cutCoordinate vertical p < cut

private theorem cut_axes (A : Finset Site) (vertical : Bool) (cut : ℤ) :
    let test := beforeCut vertical cut
    let L := A.filter test
    let R := A.filter (fun p => ¬ test p)
    ∃ X Y : Finset ℤ, X.card ≤ 1 ∧ Y.card ≤ 1 ∧
      ∀ C ∈ ({L,R} : Finset (Finset Site)), axesAdded A C X Y := by
  let X : Finset ℤ := if vertical then {cut} else ∅
  let Y : Finset ℤ := if vertical then ∅ else {cut}
  let test := beforeCut vertical cut
  have alongH (p : Site) (hp : p.2 ∉ Y) : test p ↔ test (p.1, p.2 - 1) := by
    cases vertical
    · simp [Y, test, beforeCut, cutCoordinate] at hp ⊢
      omega
    · simp [test, beforeCut, cutCoordinate]
  have alongV (p : Site) (hp : p.1 ∉ X) : test p ↔ test (p.1 - 1, p.2) := by
    cases vertical
    · simp [test, beforeCut, cutCoordinate]
    · simp [X, test, beforeCut, cutCoordinate] at hp ⊢
      omega
  refine ⟨X, Y, by cases vertical <;> simp [X], by cases vertical <;> simp [Y], ?_⟩
  intro C hC
  rcases Finset.mem_insert.mp hC with rfl | hC
  · exact filter_axes A test X Y alongH alongV
  · obtain rfl := Finset.mem_singleton.mp hC
    exact filter_axes A (fun p => ¬ test p) X Y
      (fun p hp => not_congr (alongH p hp)) (fun p hp => not_congr (alongV p hp))

private theorem box_split (W : Finset Site) (B : CellBox) (large : 1 < (boxCells W B).card) :
    ∃ B₁ B₂ : CellBox,
      let A := boxCells W B
      let L := boxCells W B₁
      let R := boxCells W B₂
      L ∪ R = A ∧ Disjoint L R ∧ L.card < A.card ∧ R.card < A.card ∧
        ∃ X Y : Finset ℤ, X.card ≤ 1 ∧ Y.card ≤ 1 ∧
          ∀ C ∈ ({L,R} : Finset (Finset Site)), axesAdded A C X Y := by
  let A := boxCells W B
  obtain ⟨p, hp, q, hq, ne⟩ := Finset.one_lt_card.mp large
  have ordered :
      ∃ (vertical : Bool) (u v : Site), u ∈ A ∧ v ∈ A ∧ cutCoordinate vertical u < cutCoordinate vertical v := by
    by_cases same : p.1 = q.1
    · have other : p.2 ≠ q.2 := fun eq => ne (Prod.ext same eq)
      rcases lt_or_gt_of_ne other with lt | lt
      · exact ⟨false, p, q, hp, hq, lt⟩
      · exact ⟨false, q, p, hq, hp, lt⟩
    · rcases lt_or_gt_of_ne same with lt | lt
      · exact ⟨true, p, q, hp, hq, lt⟩
      · exact ⟨true, q, p, hq, hp, lt⟩
  obtain ⟨vertical, u, v, hu, hv, lt⟩ := ordered
  let cut := cutCoordinate vertical v
  let test := beforeCut vertical cut
  let L := A.filter test
  let R := A.filter (fun p => ¬ test p)
  have cover : L ∪ R = A := Finset.filter_union_filter_not_eq _ _
  have apart : Disjoint L R := Finset.disjoint_filter_filter_not _ _ _
  have left : L.card < A.card := Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨v, hv, fun hit => (lt_irrefl cut) (Finset.mem_filter.mp hit).2⟩
  have right : R.card < A.card := Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨u, hu, fun hit => (Finset.mem_filter.mp hit).2 lt⟩
  have supports := cut_axes A vertical cut
  have atV : inCellBox B v := (Finset.mem_filter.mp hv).2
  cases vertical with
  | false =>
    let B₁ : CellBox := { B with top := cut }
    let B₂ : CellBox := { B with bottom := cut }
    have cutWithin : B.bottom ≤ cut ∧ cut < B.top := ⟨atV.2.2.1, atV.2.2.2⟩
    have eqL : boxCells W B₁ = L := by
      ext p
      simp only [L, A, boxCells, Finset.mem_filter, inCellBox, B₁, test, beforeCut, cutCoordinate,
        Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨mem, xl, xr, yl, yr⟩
        exact ⟨⟨mem, xl, xr, yl, yr.trans cutWithin.2⟩, yr⟩
      · rintro ⟨⟨mem, xl, xr, yl, _⟩, yr⟩
        exact ⟨mem, xl, xr, yl, yr⟩
    have eqR : boxCells W B₂ = R := by
      ext p
      simp only [R, A, boxCells, Finset.mem_filter, inCellBox, B₂, test, beforeCut, cutCoordinate,
        Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨mem, xl, xr, yl, yr⟩
        exact ⟨⟨mem, xl, xr, cutWithin.1.trans yl, yr⟩, not_lt_of_ge yl⟩
      · rintro ⟨⟨mem, xl, xr, _, yr⟩, yl⟩
        exact ⟨mem, xl, xr, le_of_not_gt yl, yr⟩
    exact ⟨B₁, B₂, by rw [eqL, eqR]; exact ⟨cover, apart, left, right, supports⟩⟩
  | true =>
    let B₁ : CellBox := { B with right := cut }
    let B₂ : CellBox := { B with left := cut }
    have cutWithin : B.left ≤ cut ∧ cut < B.right := ⟨atV.1, atV.2.1⟩
    have eqL : boxCells W B₁ = L := by
      ext p
      simp only [L, A, boxCells, Finset.mem_filter, inCellBox, B₁, test, beforeCut, cutCoordinate,
        if_true]
      constructor
      · rintro ⟨mem, xl, xr, yl, yr⟩
        exact ⟨⟨mem, xl, xr.trans cutWithin.2, yl, yr⟩, xr⟩
      · rintro ⟨⟨mem, xl, _, yl, yr⟩, xr⟩
        exact ⟨mem, xl, xr, yl, yr⟩
    have eqR : boxCells W B₂ = R := by
      ext p
      simp only [R, A, boxCells, Finset.mem_filter, inCellBox, B₂, test, beforeCut, cutCoordinate,
        if_true]
      constructor
      · rintro ⟨mem, xl, xr, yl, yr⟩
        exact ⟨⟨mem, cutWithin.1.trans xl, xr, yl, yr⟩, not_lt_of_ge xl⟩
      · rintro ⟨⟨mem, _, xr, yl, yr⟩, xl⟩
        exact ⟨mem, le_of_not_gt xl, xr, yl, yr⟩
    exact ⟨B₁, B₂, by rw [eqL, eqR]; exact ⟨cover, apart, left, right, supports⟩⟩

private theorem box_contains_cells (W : Finset Site) (nonempty : W.Nonempty) :
    ∃ B : CellBox, boxCells W B = W := by
  obtain ⟨l, _, lowX⟩ := W.exists_min_image Prod.fst nonempty
  obtain ⟨r, _, highX⟩ := W.exists_max_image Prod.fst nonempty
  obtain ⟨b, _, lowY⟩ := W.exists_min_image Prod.snd nonempty
  obtain ⟨t, _, highY⟩ := W.exists_max_image Prod.snd nonempty
  refine ⟨⟨l.1, r.1 + 1, b.2, t.2 + 1⟩, Finset.Subset.antisymm (Finset.filter_subset _ _) ?_⟩
  intro p hp
  have xTop : p.1 < r.1 + 1 := by have := highX p hp; omega
  have yTop : p.2 < t.2 + 1 := by have := highY p hp; omega
  exact Finset.mem_filter.mpr ⟨hp, lowX p hp, xTop, lowY p hp, yTop⟩

private theorem two_axis_card (a b : ℤ) : ({a,b} : Finset ℤ).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by simp)

private theorem bisect_one_axis (W : Finset Site) (P : Finset Site → Prop)
    (small : ∀ A ⊆ W, A.card ≤ 1 → P A)
    (step : ∀ A ⊆ W,
      (∃ X Y : Finset ℤ, X.card ≤ 2 ∧ Y.card ≤ 2 ∧ axesAdded W A X Y) →
      ∀ L R : Finset Site, L ∪ R = A → Disjoint L R →
      (∃ X Y : Finset ℤ, X.card ≤ 1 ∧ Y.card ≤ 1 ∧
        ∀ B ∈ ({L,R} : Finset (Finset Site)), axesAdded A B X Y) →
      P L → P R → P A) : P W := by
  by_cases ne : W.Nonempty
  · obtain ⟨B, all⟩ := box_contains_cells W ne
    have recurse (A : Finset Site) : (∃ B, boxCells W B = A) → P A := by
      induction A using (measure Finset.card).wf.induction with
      | h A ih =>
        rintro ⟨B, rfl⟩
        have sub : boxCells W B ⊆ W := Finset.filter_subset _ _
        by_cases few : (boxCells W B).card ≤ 1
        · exact small _ sub few
        · obtain ⟨B₁, B₂, cover, separate, left, right, cut⟩ := box_split W B (by omega)
          exact step _ sub ⟨_, _, two_axis_card _ _, two_axis_card _ _, box_axes W B⟩
            _ _ cover separate cut (ih _ left ⟨B₁, rfl⟩) (ih _ right ⟨B₂, rfl⟩)
    exact recurse W ⟨B, all⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    exact small W Finset.Subset.rfl (by simp [empty])

/-- To prove a statement about an arbitrary finite set of grid cells,
bisect the cells and recurse. Each node has at most two additional
axes per direction relative to the original cells. -/
theorem bisect_cells (W : Finset Site) (P : Finset Site → Prop)
    (small : ∀ A ⊆ W, A.card ≤ 1 → P A)
    (step : ∀ A ⊆ W,
      (∃ X Y : Finset ℤ, X.card ≤ 2 ∧ Y.card ≤ 2 ∧
        (∀ p, hor A p → hor W p ∨ p.2 ∈ Y) ∧ (∀ p, ver A p → ver W p ∨ p.1 ∈ X)) →
      ∀ L R : Finset Site, L ∪ R = A → Disjoint L R →
      (∃ X Y : Finset ℤ, X.card ≤ 2 ∧ Y.card ≤ 2 ∧
        ∀ B ∈ ({L,R} : Finset (Finset Site)),
          (∀ p, hor B p → hor A p ∨ p.2 ∈ Y) ∧ (∀ p, ver B p → ver A p ∨ p.1 ∈ X)) →
      P L → P R → P A) : P W := by
  apply bisect_one_axis W P small
  rintro A sub axes L R cover apart ⟨X,Y,nX,nY,child⟩ left right
  exact step A sub axes L R cover apart
    ⟨X,Y,nX.trans (by decide),nY.trans (by decide),child⟩ left right

/-- Both children of a bisection have a common allowance of at most
three axes per direction, measured from the original cells. -/
theorem bisect_cells_combined (W : Finset Site) (P : Finset Site → Prop)
    (small : ∀ A ⊆ W, A.card ≤ 1 → P A)
    (step : ∀ A ⊆ W, ∀ L R : Finset Site, L ∪ R = A → Disjoint L R →
      (∃ X Y : Finset ℤ, X.card ≤ 3 ∧ Y.card ≤ 3 ∧
        ∀ B ∈ ({L,R} : Finset (Finset Site)),
          (∀ p, hor B p → hor W p ∨ p.2 ∈ Y) ∧ (∀ p, ver B p → ver W p ∨ p.1 ∈ X)) →
      P L → P R → P A) : P W := by
  apply bisect_one_axis W P small
  rintro A sub ⟨X, Y, nx, ny, horizontal, vertical⟩ L R cover apart
    ⟨U, V, nu, nv, cut⟩ left right
  apply step A sub L R cover apart _ left right
  refine ⟨X ∪ U, Y ∪ V, (Finset.card_union_le _ _).trans (by omega),
    (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro B hB
  obtain ⟨h, v⟩ := cut B hB
  refine ⟨fun p edge => ?_, fun p edge => ?_⟩
  · rcases h p edge with old | cutEdge
    · exact (horizontal p old).imp_right (Finset.mem_union_left _)
    · exact Or.inr (Finset.mem_union_right _ cutEdge)
  · rcases v p edge with old | cutEdge
    · exact (vertical p old).imp_right (Finset.mem_union_left _)
    · exact Or.inr (Finset.mem_union_right _ cutEdge)

end Lax610153Proofs
