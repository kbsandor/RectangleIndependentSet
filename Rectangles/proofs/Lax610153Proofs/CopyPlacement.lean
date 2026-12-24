import Lax610153Proofs.CopyRestore
import Lax610153Proofs.WeightedCopies
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines

private def projection (s : Segment) (axis : Bool) : Set ℝ :=
  Set.Icc (copyEndpoint axis false s) (copyEndpoint axis true s)

private theorem endpoints_le (s : Segment) (axis : Bool) :
    copyEndpoint axis false s ≤ copyEndpoint axis true s := by
  by_cases h : s.vertical = axis
  · simpa [copyEndpoint, h] using s.length_pos.le
  · simp [copyEndpoint, h]

private theorem endpoint_mem_projection (s : Segment) (axis e : Bool) :
    copyEndpoint axis e s ∈ projection s axis := by
  cases e
  · exact ⟨le_rfl, endpoints_le s axis⟩
  · exact ⟨endpoints_le s axis, le_rfl⟩

private theorem points_as_projections (s : Segment) :
    points s = projection s false ×ˢ projection s true := by
  cases h : s.vertical <;> simp [projection, points, copyEndpoint, h, trace, Set.Icc_self]

private def translate (s : Segment) (a : ℝ) : Segment :=
  ⟨s.vertical, s.lo + a, s.hi + a, s.level + a, by linarith [s.length_pos]⟩

private theorem endpoint_translate (s : Segment) (a : ℝ) (axis e : Bool) :
    copyEndpoint axis e (translate s a) = copyEndpoint axis e s + a := by
  cases axis <;> cases e <;> cases h : s.vertical <;> simp [copyEndpoint, translate, h]

private theorem finite_positive_gap (Z : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Z, ∀ b ∈ Z, a < b → δ ≤ b - a := by
  classical
  let P := (Z ×ˢ Z).filter fun p => p.1 < p.2
  by_cases h : P.Nonempty
  · obtain ⟨p, hp, minGap⟩ := Finset.exists_min_image P (fun p => p.2 - p.1) h
    exact ⟨p.2 - p.1, sub_pos.mpr (Finset.mem_filter.mp hp).2, fun a ha b hb ab =>
      minGap (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ab⟩)⟩
  · exact ⟨1, zero_lt_one, fun a ha b hb ab =>
      (h ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, ab⟩⟩).elim⟩

private theorem intervals_separated {a b l u : ℝ} (ab : a ≤ b) (lu : l ≤ u) :
    Disjoint (Set.Icc a b) (Set.Icc l u) ↔ b < l ∨ u < a := by
  refine ⟨fun dis => ?_, ?_⟩
  · by_contra! overlap
    have first : max a l ∈ Set.Icc a b := ⟨le_max_left .., max_le ab overlap.1⟩
    have second : max a l ∈ Set.Icc l u := ⟨le_max_right .., max_le overlap.2 lu⟩
    exact Set.disjoint_left.mp dis first second
  · rintro (early | late)
    · exact Set.disjoint_left.mpr (fun _ hx hy => early.not_ge (hy.1.trans hx.2))
    · exact Set.disjoint_left.mpr (fun _ hx hy => late.not_ge (hx.1.trans hy.2))

/-- Copies translate by distinct small steps along both axes. This keeps
them inside the frame and preserves all strict endpoint comparisons. -/
theorem copy_placement {ι : Type} {S : ι → Segment} {V : Finset ι} {B : Box ℝ}
    (free : Free S V B) (n : ι → ℕ) :
    ∃ T : ι × ℕ → Segment,
      Free T (indexed_copies V n) B ∧
      (∀ p ∈ indexed_copies V n, (T p).vertical = (S p.1).vertical) ∧
      ∀ p ∈ indexed_copies V n, ∀ q ∈ indexed_copies V n, ∀ axis e f : Bool,
        copyEndpoint axis e (S p.1) < copyEndpoint axis f (S q.1) →
          copyEndpoint axis e (T p) < copyEndpoint axis f (T q) := by
  classical
  let coordinates := ({B.x.lo, B.x.hi, B.y.lo, B.y.hi} : Finset ℝ) ∪
    (V ×ˢ (Finset.univ : Finset (Bool × Bool))).image
      (fun p => copyEndpoint p.2.1 p.2.2 (S p.1))
  have member (i : ι) (hi : i ∈ V) (a e : Bool) :
      copyEndpoint a e (S i) ∈ coordinates :=
    Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,a,e), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
  obtain ⟨δ, positive, gap⟩ := finite_positive_gap coordinates
  let K := V.sup n
  let step : ℝ := δ / ((K : ℝ) + 1)
  have den : 0 < (K : ℝ) + 1 := by positivity
  have stepPos : 0 < step := div_pos positive den
  let shift (k : ℕ) : ℝ := step * (k : ℝ)
  have small (p : ι × ℕ) (hp : p ∈ indexed_copies V n) :
      0 ≤ shift p.2 ∧ shift p.2 < δ := by
    have bound : p.2 ≤ K :=
      (mem_indexed_copies.mp hp).2.le.trans (Finset.le_sup (f := n) (mem_indexed_copies.mp hp).1)
    have castBound : (p.2 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr bound
    refine ⟨mul_nonneg stepPos.le (Nat.cast_nonneg _), ?_⟩
    calc
      shift p.2 < step * ((K : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) stepPos
      _ = δ := div_mul_cancel₀ _ den.ne'
  let T (p : ι × ℕ) := translate (S p.1) (shift p.2)
  have ordered (p q : ι × ℕ) (hp : p ∈ indexed_copies V n) (hq : q ∈ indexed_copies V n)
      (axis e f : Bool) (before : copyEndpoint axis e (S p.1) < copyEndpoint axis f (S q.1)) :
      copyEndpoint axis e (T p) < copyEndpoint axis f (T q) := by
    have m := gap _ (member _ (mem_indexed_copies.mp hp).1 axis e)
      _ (member _ (mem_indexed_copies.mp hq).1 axis f) before
    have a := (small p hp).2
    have b := (small q hq).1
    simp only [T, endpoint_translate]
    linarith
  have endpointDistinct (p q : ι × ℕ) (hp : p ∈ indexed_copies V n)
      (hq : q ∈ indexed_copies V n) (other : p ≠ q) (axis e f : Bool) :
      copyEndpoint axis e (T p) ≠ copyEndpoint axis f (T q) := by
    intro clash
    rcases lt_trichotomy (copyEndpoint axis e (S p.1)) (copyEndpoint axis f (S q.1)) with h | h | h
    · exact (ordered p q hp hq axis e f h).ne clash
    · by_cases same : p.1 = q.1
      · have shift_eq : shift p.2 = shift q.2 := by
          simp only [T, endpoint_translate, h] at clash
          exact add_left_cancel clash
        have index : p.2 = q.2 := by
          have castIndex : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ stepPos.ne' shift_eq
          exact Nat.cast_injective castIndex
        exact other (Prod.ext same index)
      · have distinct : Disjoint (heights (if axis then S p.1 else turn (S p.1)))
            (heights (if axis then S q.1 else turn (S q.1))) := by
          cases axis
          · exact free.distinctX (mem_indexed_copies.mp hp).1 (mem_indexed_copies.mp hq).1 same
          · exact free.distinctY (mem_indexed_copies.mp hp).1 (mem_indexed_copies.mp hq).1 same
        exact Set.disjoint_left.mp distinct
          (copyEndpoint_mem_heights axis e (S p.1))
          ((mem_heights_iff_copyEndpoint _ _ _).mpr ⟨f,h.symm⟩)
    · exact (ordered q p hq hp axis f e h).ne clash.symm
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl, fun p hp q hq => ordered p q hp hq⟩
  · intro p hp z hz
    have original := free.inside p.1 (mem_indexed_copies.mp hp).1
    have inOld (e : Bool) : (copyEndpoint false e (S p.1), copyEndpoint true e (S p.1)) ∈
        openBox B := original (by
      rw [points_as_projections]
      exact ⟨endpoint_mem_projection (S p.1) false e, endpoint_mem_projection (S p.1) true e⟩)
    have marginX := gap _ (member _ (mem_indexed_copies.mp hp).1 false true)
      B.x.hi (by simp [coordinates]) (inOld true).1.2
    have marginY := gap _ (member _ (mem_indexed_copies.mp hp).1 true true)
      B.y.hi (by simp [coordinates]) (inOld true).2.2
    rw [points_as_projections] at hz
    have xlo := hz.1.1
    have xhi := hz.1.2
    have ylo := hz.2.1
    have yhi := hz.2.2
    simp only [T, endpoint_translate] at xlo xhi ylo yhi
    have hx := (inOld false).1.1
    have hy := (inOld false).2.1
    have shifts := small p hp
    exact ⟨⟨by linarith [shifts.1], by linarith [shifts.2]⟩,
      ⟨by linarith [shifts.1], by linarith [shifts.2]⟩⟩
  · intro p hp q hq other
    have transfer (axis : Bool) (d : Disjoint (projection (S p.1) axis) (projection (S q.1) axis)) :
        Disjoint (projection (T p) axis) (projection (T q) axis) := by
      have src := (intervals_separated (endpoints_le (S p.1) axis) (endpoints_le (S q.1) axis)).mp d
      apply (intervals_separated (endpoints_le (T p) axis) (endpoints_le (T q) axis)).mpr
      exact src.imp (ordered p q hp hq axis true false) (ordered q p hq hp axis true false)
    have parallel_disjoint (axis : Bool) (pnormal : (T p).vertical ≠ axis)
        (qnormal : (T q).vertical ≠ axis) :
        Disjoint (projection (T p) axis) (projection (T q) axis) := by
      have neq := endpointDistinct p q hp hq other axis false false
      have levels : (T p).level ≠ (T q).level := by simpa [copyEndpoint, pnormal, qnormal] using neq
      simpa [projection, copyEndpoint, pnormal, qnormal, Set.Icc_self] using
        (Set.disjoint_singleton.mpr levels)
    change Disjoint (points (T p)) (points (T q))
    rw [points_as_projections, points_as_projections, Set.disjoint_prod]
    by_cases same : p.1 = q.1
    · cases h : (S p.1).vertical
      · exact Or.inr (parallel_disjoint true (by simp [T, translate, h]) (by simp [T, translate, ← same, h]))
      · exact Or.inl (parallel_disjoint false (by simp [T, translate, h]) (by simp [T, translate, ← same, h]))
    · have src := free.separate (mem_indexed_copies.mp hp).1 (mem_indexed_copies.mp hq).1 same
      change Disjoint (points (S p.1)) (points (S q.1)) at src
      rw [points_as_projections, points_as_projections, Set.disjoint_prod] at src
      exact src.imp (transfer false) (transfer true)
  · intro p hp q hq other
    apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨e,he⟩ := (mem_heights_iff_copyEndpoint true (T p) a).mp ha
    obtain ⟨f,hf⟩ := (mem_heights_iff_copyEndpoint true (T q) a).mp hb
    exact endpointDistinct p q hp hq other true e f (he.trans hf.symm)
  · intro p hp q hq other
    apply Set.disjoint_left.mpr
    intro a ha hb
    obtain ⟨e,he⟩ := (mem_heights_iff_copyEndpoint false (T p) a).mp ha
    obtain ⟨f,hf⟩ := (mem_heights_iff_copyEndpoint false (T q) a).mp hb
    exact endpointDistinct p q hp hq other false e f (he.trans hf.symm)

end Lax610153Proofs
