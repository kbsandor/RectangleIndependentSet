import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Groups Lax610153.Spines

private theorem interior_rectangle (R : Cell) : interior (boxSet R) = openBox R := by
  rw [boxSet, openBox, interior_prod_eq, interior_Icc, interior_Icc]

private theorem rectangle_subset {Q R : Cell}
    (xl : R.x.lo ≤ Q.x.lo) (xr : Q.x.hi ≤ R.x.hi)
    (yl : R.y.lo ≤ Q.y.lo) (yr : Q.y.hi ≤ R.y.hi) : boxSet Q ⊆ boxSet R :=
  fun _ hp => ⟨⟨xl.trans hp.1.1, hp.1.2.trans xr⟩, ⟨yl.trans hp.2.1, hp.2.2.trans yr⟩⟩

private theorem interiors_apart_x {Q R : Cell} (h : Q.x.hi ≤ R.x.lo) :
    Disjoint (interior (boxSet Q)) (interior (boxSet R)) := by
  rw [interior_rectangle, interior_rectangle]
  exact Set.disjoint_left.mpr fun _ hQ hR => (hQ.1.2.trans_le h).not_ge hR.1.1.le

private theorem interiors_apart_y {Q R : Cell} (h : Q.y.hi ≤ R.y.lo) :
    Disjoint (interior (boxSet Q)) (interior (boxSet R)) := by
  rw [interior_rectangle, interior_rectangle]
  exact Set.disjoint_left.mpr fun _ hQ hR => (hQ.2.2.trans_le h).not_ge hR.2.1.le

/-- The part of a rectangle outside a protected box is covered by at most four
closed strips. Shared boundaries are allowed, while interiors are disjoint. -/
theorem box_remainder {R S : Cell} (r : proper R) (_s : proper S) :
    ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 4 ∧
      (∀ Q ∈ F, proper Q ∧ boxSet Q ⊆ boxSet R ∧
        Disjoint (interior (boxSet Q)) (interior (boxSet S))) ∧
      F.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧
      (∀ p ∈ boxSet R, p ∈ boxSet S ∨ ∃ Q ∈ F, p ∈ boxSet Q) := by
  classical
  by_cases separate : Disjoint (openBox R) (openBox S)
  · refine ⟨{R}, Set.finite_singleton _, by simp, ?_, ?_, ?_⟩
    · rintro Q (h : Q = R)
      subst Q
      exact ⟨r, Set.Subset.rfl, by simpa only [interior_rectangle] using separate⟩
    · intro Q hQ T hT diff
      exact (diff ((Set.mem_singleton_iff.mp hQ).trans (Set.mem_singleton_iff.mp hT).symm)).elim
    · exact fun p hp => Or.inr ⟨R, Set.mem_singleton _, hp⟩
  obtain ⟨z, zR, zS⟩ := Set.not_disjoint_iff.mp separate
  let a := max R.x.lo S.x.lo
  let b := min R.x.hi S.x.hi
  let c := max R.y.lo S.y.lo
  let d := min R.y.hi S.y.hi
  have xwide : a < b := (max_lt zR.1.1 zS.1.1).trans (lt_min zR.1.2 zS.1.2)
  have ywide : c < d := (max_lt zR.2.1 zS.2.1).trans (lt_min zR.2.2 zS.2.2)
  have xa : R.x.lo ≤ a := le_max_left _ _
  have xb : b ≤ R.x.hi := min_le_left _ _
  have yc : R.y.lo ≤ c := le_max_left _ _
  have yd : d ≤ R.y.hi := min_le_left _ _
  let left : Cell := ⟨⟨R.x.lo, a⟩, R.y⟩
  let right : Cell := ⟨⟨b, R.x.hi⟩, R.y⟩
  let bottom : Cell := ⟨⟨a, b⟩, ⟨R.y.lo, c⟩⟩
  let top : Cell := ⟨⟨a, b⟩, ⟨d, R.y.hi⟩⟩
  let raw : Set Cell := {left, right, bottom, top}
  let F : Set Cell := {Q ∈ raw | proper Q}
  have finite : raw.Finite := (((Set.finite_singleton top).insert bottom).insert right).insert left
  have count : raw.ncard ≤ 4 :=
    calc
      raw.ncard ≤ ({right, bottom, top} : Set Cell).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (({bottom, top} : Set Cell).ncard + 1) + 1 :=
        Nat.add_le_add_right (Set.ncard_insert_le _ _) _
      _ ≤ ((({top} : Set Cell).ncard + 1) + 1) + 1 := by
        gcongr
        exact Set.ncard_insert_le _ _
      _ = 4 := by simp
  have sub : F ⊆ raw := fun _ h => h.1
  have which {Q : Cell} (h : Q ∈ raw) : Q = left ∨ Q = right ∨ Q = bottom ∨ Q = top := by
    simpa only [raw, Set.mem_insert_iff, Set.mem_singleton_iff] using h
  refine ⟨F, finite.subset sub, (Set.ncard_le_ncard sub finite).trans count, ?_, ?_, ?_⟩
  · intro Q hQ
    have good := hQ.2
    refine ⟨good, ?_⟩
    rcases which hQ.1 with rfl | rfl | rfl | rfl
    · refine ⟨rectangle_subset le_rfl (xwide.le.trans xb) le_rfl le_rfl,
        interiors_apart_x (Q := left) (R := S) ?_⟩
      have pos : R.x.lo < a := good.1
      exact max_le (by by_contra! h; exact pos.ne (max_eq_left h.le).symm) le_rfl
    · refine ⟨rectangle_subset (xa.trans xwide.le) le_rfl le_rfl le_rfl,
        (interiors_apart_x (Q := S) (R := right) ?_).symm⟩
      have pos : b < R.x.hi := good.1
      exact le_min (by by_contra! h; exact pos.ne (min_eq_left h.le)) le_rfl
    · refine ⟨rectangle_subset xa xb le_rfl (ywide.le.trans yd),
        interiors_apart_y (Q := bottom) (R := S) ?_⟩
      have pos : R.y.lo < c := good.2
      exact max_le (by by_contra! h; exact pos.ne (max_eq_left h.le).symm) le_rfl
    · refine ⟨rectangle_subset xa xb (yc.trans ywide.le) le_rfl,
        (interiors_apart_y (Q := S) (R := top) ?_).symm⟩
      have pos : d < R.y.hi := good.2
      exact le_min (by by_contra! h; exact pos.ne (min_eq_left h.le)) le_rfl
  · have leftRight := interiors_apart_x (Q := left) (R := right) xwide.le
    have leftBottom := interiors_apart_x (Q := left) (R := bottom) le_rfl
    have leftTop := interiors_apart_x (Q := left) (R := top) le_rfl
    have bottomRight := interiors_apart_x (Q := bottom) (R := right) le_rfl
    have topRight := interiors_apart_x (Q := top) (R := right) le_rfl
    have bottomTop := interiors_apart_y (Q := bottom) (R := top) ywide.le
    intro Q hQ T hT diff
    rcases which hQ.1 with rfl | rfl | rfl | rfl <;>
      rcases which hT.1 with rfl | rfl | rfl | rfl
    all_goals first | exact (diff rfl).elim | assumption | exact Disjoint.symm (by assumption)
  · intro p hp
    by_cases west : p.1 < a
    · exact Or.inr ⟨left, ⟨Set.mem_insert _ _, hp.1.1.trans_lt west, r.2⟩,
        ⟨⟨hp.1.1, west.le⟩, hp.2⟩⟩
    by_cases east : b < p.1
    · exact Or.inr ⟨right, ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
        east.trans_le hp.1.2, r.2⟩, ⟨⟨east.le, hp.1.2⟩, hp.2⟩⟩
    have xmem : p.1 ∈ Set.Icc a b := ⟨le_of_not_gt west, le_of_not_gt east⟩
    by_cases south : p.2 < c
    · exact Or.inr ⟨bottom, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
        xwide, hp.2.1.trans_lt south⟩, ⟨xmem, hp.2.1, south.le⟩⟩
    by_cases north : d < p.2
    · exact Or.inr ⟨top, ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))), xwide, north.trans_le hp.2.2⟩,
        ⟨xmem, north.le, hp.2.2⟩⟩
    exact Or.inl ⟨⟨(le_max_right _ _).trans xmem.1, xmem.2.trans (min_le_right _ _)⟩,
      ⟨(le_max_right _ _).trans (le_of_not_gt south), (le_of_not_gt north).trans (min_le_right _ _)⟩⟩

end Lax610153Proofs
