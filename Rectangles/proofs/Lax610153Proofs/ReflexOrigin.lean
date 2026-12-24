import Lax610153Proofs.Grid

/-!
# Reflex corners of regularized intersections

Revised TeX lines 907–914 count each reflex corner against an input.
The argument only uses the four open quadrants near the point.
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions

/-- A reflex corner has exactly one missing local quadrant. -/
def reflexAt (P : Region) (p : Point) : Prop :=
  ∃ r u : Bool, ¬ quadrant P p r u ∧
    ∀ r' u', (r', u') ≠ (r, u) → quadrant P p r' u'

private def halfInterval (p δ : ℝ) (positive : Bool) : Set ℝ :=
  if positive then Set.Ioo p (p + δ) else Set.Ioo (p - δ) p

private theorem mem_halfInterval {p δ z : ℝ} (r : Bool) :
    z ∈ halfInterval p δ r ↔ ∃ t ∈ Set.Ioo 0 δ, offset p t r = z := by
  cases r with
  | false =>
    simp only [halfInterval, offset, Bool.false_eq_true, if_false, Set.mem_Ioo]
    constructor
    · intro hz
      exact ⟨p - z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by ring⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | true =>
    simp only [halfInterval, offset, if_true, Set.mem_Ioo]
    constructor
    · intro hz
      exact ⟨z - p, ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem halfInterval_open (p δ : ℝ) (r : Bool) : IsOpen (halfInterval p δ r) := by
  cases r <;> simpa [halfInterval] using isOpen_Ioo

private theorem halfInterval_closure_cover {p δ z : ℝ} (hd : 0 < δ)
    (hz : z ∈ Set.Ioo (p - δ) (p + δ)) : ∃ r, z ∈ closure (halfInterval p δ r) := by
  rcases le_total z p with left | right
  · refine ⟨false, ?_⟩
    simp only [halfInterval, Bool.false_eq_true, if_false]
    rw [closure_Ioo (by linarith : p - δ ≠ p)]
    exact ⟨hz.1.le, left⟩
  · refine ⟨true, ?_⟩
    simp only [halfInterval, if_true]
    rw [closure_Ioo (by linarith : p ≠ p + δ)]
    exact ⟨right, hz.2.le⟩

private theorem quadrant_mono {P Q : Region} {p : Point} {r u : Bool}
    (sub : P ⊆ Q) : quadrant P p r u → quadrant Q p r u := by
  rintro ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun x hx y hy => sub (h x hx y hy)⟩

private theorem quadrant_product {P : Region} {p : Point} {r u : Bool} {δ : ℝ}
    (h : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      (offset p.1 x r, offset p.2 y u) ∈ P) :
    halfInterval p.1 δ r ×ˢ halfInterval p.2 δ u ⊆ P := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨s, hs, rfl⟩ := (mem_halfInterval r).mp hx
  obtain ⟨t, ht, rfl⟩ := (mem_halfInterval u).mp hy
  exact h s hs t ht

private theorem quadrant_of_interior {P : Region} {p : Point} (inside : p ∈ interior P)
    (r u : Bool) : quadrant P p r u := by
  obtain ⟨δ, hδ, contained⟩ := Metric.isOpen_iff.mp isOpen_interior p inside
  refine ⟨δ, hδ, fun x hx y hy => interior_subset (contained ?_)⟩
  rw [← ball_prod_same p.1 p.2, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  constructor
  · cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] <;>
      exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  · cases u <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] <;>
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

private theorem interior_of_quadrants {P : Region} {p : Point} (closed : IsClosed P)
    (all : ∀ r u, quadrant P p r u) : p ∈ interior P := by
  obtain ⟨dtt, ptt, htt⟩ := all true true
  obtain ⟨dtf, ptf, htf⟩ := all true false
  obtain ⟨dft, pft, hft⟩ := all false true
  obtain ⟨dff, pff, hff⟩ := all false false
  let δ := min (min dtt dtf) (min dft dff)
  have hδ : 0 < δ := lt_min (lt_min ptt ptf) (lt_min pft pff)
  have left : δ ≤ min dtt dtf := min_le_left _ _
  have right : δ ≤ min dft dff := min_le_right _ _
  have smaller {d t : ℝ} (le : δ ≤ d) (ht : t ∈ Set.Ioo 0 δ) : t ∈ Set.Ioo 0 d :=
    ⟨ht.1, ht.2.trans_le le⟩
  have filled (r u : Bool) : halfInterval p.1 δ r ×ˢ halfInterval p.2 δ u ⊆ P := by
    apply quadrant_product
    intro x hx y hy
    cases r <;> cases u
    · have le := right.trans (min_le_right dft dff)
      exact hff x (smaller le hx) y (smaller le hy)
    · have le := right.trans (min_le_left dft dff)
      exact hft x (smaller le hx) y (smaller le hy)
    · have le := left.trans (min_le_right dtt dtf)
      exact htf x (smaller le hx) y (smaller le hy)
    · have le := left.trans (min_le_left dtt dtf)
      exact htt x (smaller le hx) y (smaller le hy)
  have contained : Metric.ball p δ ⊆ P := by
    rintro ⟨x, y⟩ hz
    rw [← ball_prod_same p.1 p.2, Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hz
    obtain ⟨r, hx⟩ := halfInterval_closure_cover hδ hz.1
    obtain ⟨u, hy⟩ := halfInterval_closure_cover hδ hz.2
    have mem : (x, y) ∈ closure (halfInterval p.1 δ r ×ˢ halfInterval p.2 δ u) := by
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    exact closure_minimal (filled r u) closed mem
  exact interior_maximal contained Metric.isOpen_ball (Metric.mem_ball_self hδ)

private theorem quadrant_regular_iff {P : Region} {p : Point} {r u : Bool}
    (closed : IsClosed P) : quadrant (closure (interior P)) p r u ↔ quadrant P p r u := by
  refine ⟨quadrant_mono (closure_minimal interior_subset closed), ?_⟩
  rintro ⟨δ, hδ, h⟩
  have sub := interior_maximal (quadrant_product h)
    ((halfInterval_open p.1 δ r).prod (halfInterval_open p.2 δ u))
  refine ⟨δ, hδ, fun x hx y hy => subset_closure (sub ?_)⟩
  exact ⟨(mem_halfInterval r).mpr ⟨x, hx, rfl⟩, (mem_halfInterval u).mpr ⟨y, hy, rfl⟩⟩

private theorem quadrant_finset_inter_iff {ι : Type*} (F : Finset ι) (R : ι → Region)
    {p : Point} {r u : Bool} : quadrant (⋂ i ∈ F, R i) p r u ↔ ∀ i ∈ F, quadrant (R i) p r u := by
  classical
  constructor
  · intro h i hi
    exact quadrant_mono (fun _ hz => Set.mem_iInter₂.mp hz i hi) h
  · induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, zero_lt_one, by simp⟩
    | @insert i F hi ih =>
      intro all
      obtain ⟨d, hd, here⟩ := all i (Finset.mem_insert_self i F)
      obtain ⟨e, he, rest⟩ := ih fun j hj => all j (Finset.mem_insert_of_mem hj)
      refine ⟨min d e, lt_min hd he, fun x hx y hy => Set.mem_iInter₂.mpr ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact here x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
          y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
      · exact Set.mem_iInter₂.mp (rest x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
          y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩) j hj

/-- A reflex point contributes the usual `false` turn incidence. -/
theorem reflexAt_corner {P : Region} {p : Point} (h : reflexAt P p) : (p, false) ∈ corners P := by
  obtain ⟨r, u, missing, present⟩ := h
  have pattern (r' u' : Bool) : quadrant P p r' u' ↔ (r', u') ≠ (r, u) := by
    refine ⟨?_, present r' u'⟩
    intro q eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact missing q
  simp only [corners, Set.mem_ofPred_eq, pattern]
  cases r <;> cases u <;> decide

/-- Each input has all the occupied quadrants of the regularized
intersection. Some input also omits its sole missing quadrant. -/
theorem reflex_regular_intersection {ι : Type*} (F : Finset ι) (R : ι → Region)
    (closed : ∀ i ∈ F, IsClosed (R i)) {p : Point}
    (h : reflexAt (closure (interior (⋂ i ∈ F, R i))) p) :
    (∀ i ∈ F, p ∈ interior (R i) ∨ reflexAt (R i) p) ∧
      ∃ i ∈ F, reflexAt (R i) p := by
  classical
  obtain ⟨r, u, missing, present⟩ := h
  have quadrants (r' u' : Bool) :
      quadrant (closure (interior (⋂ i ∈ F, R i))) p r' u' ↔ ∀ i ∈ F, quadrant (R i) p r' u' :=
    (quadrant_regular_iff (isClosed_biInter closed)).trans (quadrant_finset_inter_iff F R)
  have occup (i : ι) (hi : i ∈ F) (r' u' : Bool) (ne : (r', u') ≠ (r, u)) :
      quadrant (R i) p r' u' := (quadrants r' u').mp (present r' u' ne) i hi
  have reflex (i : ι) (hi : i ∈ F) (none : ¬ quadrant (R i) p r u) : reflexAt (R i) p :=
    ⟨r, u, none, occup i hi⟩
  constructor
  · intro i hi
    by_cases extra : quadrant (R i) p r u
    · left
      apply interior_of_quadrants (closed i hi)
      intro r' u'
      by_cases eq : (r', u') = (r, u)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact extra
      · exact occup i hi r' u' eq
    · exact Or.inr (reflex i hi extra)
  · by_contra none
    apply missing ((quadrants r u).mpr ?_)
    intro i hi
    by_contra no
    exact none ⟨i, hi, reflex i hi no⟩

/-- Specialization to the finite unions of positive-area closed boxes used as regions. -/
theorem region_reflex_regular_intersection {ι : Type*} (F : Finset ι) (R : ι → Region)
    (regions : ∀ i ∈ F, IsRegion (R i)) {p : Point}
    (h : reflexAt (closure (interior (⋂ i ∈ F, R i))) p) :
    (∀ i ∈ F, p ∈ interior (R i) ∨ reflexAt (R i) p) ∧
      ∃ i ∈ F, reflexAt (R i) p := by
  apply reflex_regular_intersection F R _ h
  intro i hi
  obtain ⟨k, B, _, eq⟩ := regions i hi
  rw [eq]
  exact isClosed_iUnion_of_finite fun j : Fin k => isClosed_Icc.prod isClosed_Icc

private theorem quadrant_box_limits {B : Box ℝ} {p : Point} {r u : Bool}
    (h : quadrant (boxSet B) p r u) :
    ((if r then p.1 < B.x.hi else B.x.lo < p.1) ∧
      (if u then p.2 < B.y.hi else B.y.lo < p.2)) := by
  obtain ⟨δ, hδ, inside⟩ := h
  have half : δ / 2 ∈ Set.Ioo 0 δ := ⟨by linarith, by linarith⟩
  obtain ⟨hx, hy⟩ := inside (δ / 2) half (δ / 2) half
  constructor
  · cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Icc] at hx ⊢
    · linarith [hx.1]
    · linarith [hx.2]
  · cases u <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Icc] at hy ⊢
    · linarith [hy.1]
    · linarith [hy.2]

/-- A subset of the rectangular frame cannot have reflex corners on its boundary. -/
theorem reflex_inside_frame {P : Region} {B : Box ℝ} {p : Point}
    (sub : P ⊆ boxSet B) (h : reflexAt P p) : p ∈ interior (boxSet B) := by
  obtain ⟨r, u, _, present⟩ := h
  have xQuadrant (s : Bool) : quadrant (boxSet B) p s (!u) :=
    quadrant_mono sub (present s (!u) (by intro eq; cases u <;> cases eq))
  have yQuadrant (s : Bool) : quadrant (boxSet B) p (!r) s :=
    quadrant_mono sub (present (!r) s (by intro eq; cases r <;> cases eq))
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact ⟨⟨(quadrant_box_limits (xQuadrant false)).1, (quadrant_box_limits (xQuadrant true)).1⟩,
    ⟨(quadrant_box_limits (yQuadrant false)).2, (quadrant_box_limits (yQuadrant true)).2⟩⟩

/-- The current strip and preceding slab pay for their own corner incidences.
Every other reflex point is charged to a marked earlier corner in the
interior of the preceding slab. -/
theorem reflex_intersection_count {ι : Type*} (F : Finset ι) (R : ι → Region)
    (regions : ∀ i ∈ F, IsRegion (R i)) {current prior : ι}
    (currentMem : current ∈ F) (priorMem : prior ∈ F)
    (marks : Set Point) (finiteMarks : marks.Finite)
    (marked : ∀ i ∈ F, i ≠ current → i ≠ prior → ∀ p,
      p ∈ interior (R prior) → reflexAt (R i) p → p ∈ marks) :
    {p | reflexAt (closure (interior (⋂ i ∈ F, R i))) p}.ncard ≤
      sides (R current) + sides (R prior) + marks.ncard := by
  classical
  let points := {p | reflexAt (closure (interior (⋂ i ∈ F, R i))) p}
  let turn (p : Point) := (p, false)
  have injective : Function.Injective turn := fun _ _ eq => congrArg Prod.fst eq
  have finiteCurrent := corners_finite (regions current currentMem)
  have finitePrior := corners_finite (regions prior priorMem)
  have covered : turn '' points ⊆ (corners (R current) ∪ corners (R prior)) ∪ turn '' marks := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases inCurrent : turn p ∈ corners (R current)
    · exact Or.inl (Or.inl inCurrent)
    by_cases inPrior : turn p ∈ corners (R prior)
    · exact Or.inl (Or.inr inPrior)
    have origin := region_reflex_regular_intersection F R regions hp
    have interiorPrior : p ∈ interior (R prior) :=
      (origin.1 prior priorMem).resolve_right fun h => inPrior (reflexAt_corner h)
    obtain ⟨i, hi, earlier⟩ := origin.2
    have otherCurrent : i ≠ current := fun eq => inCurrent (reflexAt_corner (eq ▸ earlier))
    have otherPrior : i ≠ prior := fun eq => inPrior (reflexAt_corner (eq ▸ earlier))
    exact Or.inr ⟨p, marked i hi otherCurrent otherPrior _ interiorPrior earlier, rfl⟩
  calc
    points.ncard = (turn '' points).ncard := (injective.injOn.ncard_image).symm
    _ ≤ ((corners (R current) ∪ corners (R prior)) ∪ turn '' marks).ncard :=
      Set.ncard_le_ncard covered ((finiteCurrent.union finitePrior).union (finiteMarks.image turn))
    _ ≤ (corners (R current) ∪ corners (R prior)).ncard + (turn '' marks).ncard :=
      Set.ncard_union_le _ _
    _ ≤ _ := by
      rw [injective.injOn.ncard_image]
      exact Nat.add_le_add_right (Set.ncard_union_le _ _) _

end Lax610153Proofs
