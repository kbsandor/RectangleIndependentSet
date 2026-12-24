import Lax610153.Predecessor
import Lax610153Proofs.BandGeometry
import Lax610153Proofs.ChartMotion

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Spines Lax610153.Regions
open Lax610153.Shapes Lax610153.Patterns Lax610153.Sectors
open Lax610153.Groups Lax610153.Combs Lax610153.Pieces Lax610153.Panels
open Lax610153.Provisional Lax610153.Slices Lax610153.Predecessor

/-- Collect the indices hitting a region from a finite closed-segment cover. -/
private theorem contacts_of_cover {ι : Type} {S : ι → Segment} {V : Finset ι}
    {K : Region} {G : Finset Segment} {n : ℕ}
    (cover : ∀ p ∈ K, ∃ s ∈ G, p ∈ points s)
    (cost : ∑ s ∈ G, (contacts S V s).card ≤ n) :
    ∃ J : Finset ι, J ⊆ V ∧ J.card ≤ n ∧
      ∀ i ∈ V, (points (S i) ∩ K).Nonempty → i ∈ J := by
  classical
  let J := G.biUnion (contacts S V)
  refine ⟨J, ?_, Finset.card_biUnion_le.trans cost, ?_⟩
  · intro i hi
    obtain ⟨s, _, his⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (show i ∈ contacts S V s from his)).1
  · rintro i hi ⟨p, hp, hk⟩
    obtain ⟨s, hs, hps⟩ := cover p hk
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hi, p, hps, hp⟩⟩

theorem cut_contacts {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ}
    {K : Region} (h : CutBound S V d K) :
    ∃ J : Finset ι, J ⊆ V ∧ J.card ≤ 12 * (d + 2) ∧
      ∀ i ∈ V, (points (S i) ∩ K).Nonempty → i ∈ J := by
  obtain ⟨_, _, covers, cost⟩ := h
  exact contacts_of_cover covers.1 cost

private def SideCover (K : Region) (n : ℕ) : Prop :=
  ∃ G : Finset Segment, G.card ≤ n ∧ (∀ s ∈ G, points s ⊆ K) ∧
    ∀ p ∈ K, ∃ s ∈ G, p ∈ points s

private theorem SideCover.union {K H : Region} {m n : ℕ}
    (left : SideCover K m) (right : SideCover H n) : SideCover (K ∪ H) (m + n) := by
  classical
  obtain ⟨F, hf, fSub, fCover⟩ := left
  obtain ⟨G, hg, gSub, gCover⟩ := right
  refine ⟨F ∪ G, (Finset.card_union_le F G).trans (Nat.add_le_add hf hg), ?_, ?_⟩
  · intro s hs p hp
    rcases Finset.mem_union.mp hs with hs | hs
    · exact Or.inl (fSub s hs hp)
    · exact Or.inr (gSub s hs hp)
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨s, hs, hps⟩ := fCover p hp
      exact ⟨s, Finset.mem_union_left G hs, hps⟩
    · obtain ⟨s, hs, hps⟩ := gCover p hp
      exact ⟨s, Finset.mem_union_right F hs, hps⟩

private def edge (v : Bool) (x b t : ℝ) : Region :=
  {p | coord p v = x ∧ coord p (!v) ∈ Set.Icc b t}

private theorem chart_edge (o : Point) (a : Dir) (v : Bool) (x : ℝ)
    {b t : ℝ} (bt : b < t) : SideCover (chart o a ⁻¹' edge v x b t) 1 := by
  classical
  let a' := sign a (!v)
  let u := coord o (!v)
  let b' := if a' then u + b else u - t
  let t' := if a' then u + t else u - b
  let x' := offset (coord o v) x (sign a v)
  have length : b' < t' := by
    cases eq : a' <;> simp [b', t', eq] <;> linarith
  let s : Segment := ⟨v, b', t', x', length⟩
  have normal (z : ℝ) : rel (coord o v) (sign a v) z = x ↔ z = x' := by
    cases eq : sign a v <;> simp [rel, x', offset, eq] <;> constructor <;> intro h <;> linarith
  have tangent (z : ℝ) : rel u a' z ∈ Set.Icc b t ↔ z ∈ Set.Icc b' t' := by
    cases eq : a' <;> simp [rel, b', t', eq, Set.mem_Icc] <;>
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
  have chartCoord (z : Point) (w : Bool) :
      coord (chart o a z) w = rel (coord o w) (sign a w) (coord z w) := by
    cases w <;> rfl
  have same (p : Point) : p ∈ (chart o a ⁻¹' edge v x b t) ↔ p ∈ points s := by
    change (coord (chart o a p) v = x ∧
      coord (chart o a p) (!v) ∈ Set.Icc b t) ↔ p ∈ points s
    rw [chartCoord, chartCoord, normal, tangent]
    cases v
    · exact and_comm
    · rfl
  exact ⟨{s}, by simp, fun e he p hp => (same p).mpr
    ((Finset.mem_singleton.mp he) ▸ hp),
    fun p hp => ⟨s, Finset.mem_singleton_self s, (same p).mp hp⟩⟩

private def rectangle (l r b t : ℝ) : Region :=
  Set.Icc l r ×ˢ Set.Icc b t

private theorem rect_edges {l r b t : ℝ} (lr : l < r) (bt : b < t) :
    frontier (rectangle l r b t) =
      edge true l b t ∪ edge true r b t ∪ edge false b l r ∪ edge false t l r := by
  unfold rectangle
  rw [frontier, (isClosed_Icc.prod isClosed_Icc).closure_eq, interior_prod_eq,
    interior_Icc, interior_Icc]
  ext p
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_union,
    edge, Set.mem_ofPred_eq, coord, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false]
  grind

private theorem rect_covers (o : Point) (a : Dir) {l r b t : ℝ}
    (lr : l < r) (bt : b < t) :
    SideCover (chart o a ⁻¹' frontier (rectangle l r b t)) 4 := by
  rw [rect_edges lr bt, Set.preimage_union, Set.preimage_union, Set.preimage_union]
  exact (((chart_edge o a true l bt).union (chart_edge o a true r bt)).union
    (chart_edge o a false b lr)).union (chart_edge o a false t lr)

private theorem chart_frontier (o : Point) (a : Dir) (K : Region) :
    frontier (chart o a ⁻¹' K) = chart o a ⁻¹' frontier K := by
  obtain ⟨f, eq⟩ := chart_homeo o a
  have feq : (f : Point → Point) = chart o a := funext eq
  rw [← feq, f.preimage_frontier]

private theorem band_open_coords {l r z : Point} :
    z ∈ interior (band l r) ↔
      0 < z.1 ∧ 0 < z.2 ∧ z.1 < r.1 ∧ z.2 < r.2 ∧ (l.1 < z.1 ∨ l.2 < z.2) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy⟩ := band_inside h
    refine ⟨x, y, hx, hy, ?_⟩
    have sub : band l r ⊆ (Set.Iio l.1 ×ˢ Set.Iio l.2)ᶜ := by
      intro p hp lower
      rcases hp.2.2.2.2 with across | up
      · exact across.2.not_gt lower.1
      · exact up.2.not_gt lower.2
    have avoids := interior_mono sub h
    rw [interior_compl, closure_prod_eq, closure_Iio, closure_Iio] at avoids
    by_contra! lower
    exact avoids lower
  · rintro ⟨x, y, hx, hy, beyond⟩
    let O : Region := (Set.Ioo 0 r.1 ×ˢ Set.Ioo 0 r.2) ∩
      (Set.Ioi l.1 ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ioi l.2)
    have openO : IsOpen O :=
      (isOpen_Ioo.prod isOpen_Ioo).inter
        ((isOpen_Ioi.prod isOpen_univ).union (isOpen_univ.prod isOpen_Ioi))
    have sub : O ⊆ band l r := by
      rintro p ⟨⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩, h | h⟩
      · exact ⟨hx₀.le, hy₀.le, hx₁.le, hy₁.le, Or.inl ⟨h.1.trans hx₁, h.1.le⟩⟩
      · exact ⟨hx₀.le, hy₀.le, hx₁.le, hy₁.le, Or.inr ⟨h.2.trans hy₁, h.2.le⟩⟩
    exact interior_maximal sub openO ⟨⟨⟨x, hx⟩, y, hy⟩,
      beyond.imp (fun h => ⟨h, trivial⟩) (fun h => ⟨trivial, h⟩)⟩

private theorem bent_edges {l r : Point} (pos : 0 < l.1 ∧ 0 < l.2)
    (dx : l.1 < r.1) (dy : l.2 < r.2) :
    frontier (band l r) =
      edge false 0 l.1 r.1 ∪ edge true l.1 0 l.2 ∪ edge false l.2 0 l.1 ∪
        edge true 0 l.2 r.2 ∪ edge false r.2 0 r.1 ∪ edge true r.1 0 r.2 := by
  have closed : IsClosed (band l r) := by
    rw [band_regular ⟨pos.1.le, pos.2.le⟩ ⟨dx.le, dy.le⟩
      ⟨pos.1.trans dx, pos.2.trans dy⟩]
    exact isClosed_closure
  rw [frontier, closed.closure_eq]
  ext p
  change (p ∈ band l r ∧ ¬ p ∈ interior (band l r)) ↔ _
  rw [band_open_coords]
  simp only [band, Set.mem_union, edge, Set.mem_ofPred_eq,
    coord, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false, Set.mem_Icc,
    dx, dy, true_and]
  grind

private theorem band_covers (o : Point) (a : Dir) {l r : Point}
    (lr : l ≤ r) (pos : 0 < l.1 ∧ 0 < l.2) :
    SideCover (chart o a ⁻¹' frontier (band l r)) 6 := by
  change l.1 ≤ r.1 ∧ l.2 ≤ r.2 at lr
  rcases lr.1.lt_or_eq with dx | dx <;> rcases lr.2.lt_or_eq with dy | dy
  · rw [bent_edges pos dx dy, Set.preimage_union, Set.preimage_union, Set.preimage_union,
      Set.preimage_union, Set.preimage_union]
    exact (((((chart_edge o a false 0 dx).union (chart_edge o a true l.1 pos.2)).union
      (chart_edge o a false l.2 pos.1)).union (chart_edge o a true 0 dy)).union
      (chart_edge o a false r.2 (pos.1.trans dx))).union
      (chart_edge o a true r.1 (pos.2.trans dy))
  · have eq : band l r = rectangle l.1 r.1 0 r.2 := by
      ext p
      simp only [band, rectangle, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, dx,
        true_and, dy, lt_self_iff_false, false_and, or_false]
      grind
    rw [eq]
    obtain ⟨G, count, sub, cover⟩ := rect_covers o a dx (pos.2.trans_le lr.2)
    exact ⟨G, count.trans (by decide), sub, cover⟩
  · have eq : band l r = rectangle 0 r.1 l.2 r.2 := by
      ext p
      simp only [band, rectangle, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, dy,
        true_and, dx, lt_self_iff_false, false_and, false_or]
      grind
    rw [eq]
    obtain ⟨G, count, sub, cover⟩ := rect_covers o a (pos.1.trans_le lr.1) dy
    exact ⟨G, count.trans (by decide), sub, cover⟩
  · have eq : band l r = ∅ := by
      ext p
      simp [band, dx, dy]
    simp only [eq, frontier_empty, Set.preimage_empty]
    exact ⟨∅, by simp, by simp, by simp⟩

private theorem motion_covers {m : Motion} (h : m.valid) :
    SideCover (frontier m.region) 6 := by
  cases m with
  | flat v l r b t =>
    have lr : l < r := h.1
    by_cases bt : b < t
    · let o : Point := (0, 0)
      let a : Dir := (true, true)
      have chartId : chart o a = id := by
        funext p
        simp [chart, o, a, rel]
      have flatRect : slab v l r b t = if v then rectangle l r b t else rectangle b t l r := by
        ext p
        cases v
        · exact and_comm
        · rfl
      rw [Motion.region, if_pos bt, flatRect]
      cases v
      · obtain ⟨G, count, sub, cover⟩ := rect_covers o a bt lr
        rw [chartId, Set.preimage_id] at sub cover
        exact ⟨G, count.trans (by decide), sub, cover⟩
      · obtain ⟨G, count, sub, cover⟩ := rect_covers o a lr bt
        rw [chartId, Set.preimage_id] at sub cover
        exact ⟨G, count.trans (by decide), sub, cover⟩
    · simp only [Motion.region, if_neg bt, frontier_empty]
      exact ⟨∅, by simp, by simp, by simp⟩
  | bent o a l r f =>
    rw [Motion.region, chart_frontier]
    exact band_covers o a h.1 ⟨h.2.1, h.2.2.1⟩

/-- The frontier of a valid motion is covered by at most six closed
segments, each lying on the frontier. Degenerate time slices are allowed. -/
theorem motion_boundary_cover {m : Motion} (h : m.valid) :
    ∃ G : Finset Segment, G.card ≤ 6 ∧
      (∀ s ∈ G, points s ⊆ frontier m.region) ∧
      ∀ p ∈ frontier m.region, ∃ s ∈ G, p ∈ points s :=
  motion_covers h

/-- Collect all free indices meeting one motion's frontier. -/
theorem motion_contacts {m : Motion} {ι : Type} {S : ι → Segment} {V : Finset ι}
    {n : ℕ} (h : m.valid)
    (side : ∀ s : Segment, points s ⊆ frontier m.region → (contacts S V s).card ≤ n) :
    ∃ J : Finset ι, J ⊆ V ∧ J.card ≤ 6 * n ∧
      ∀ i ∈ V, (points (S i) ∩ frontier m.region).Nonempty → i ∈ J := by
  obtain ⟨G, count, sub, cover⟩ := motion_boundary_cover h
  apply contacts_of_cover cover
  calc
    _ ≤ ∑ _s ∈ G, n := Finset.sum_le_sum (fun s hs => side s (sub s hs))
    _ = G.card * n := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ 6 * n := Nat.mul_le_mul_right _ count

/-- Charge free indices on the actual frontier of one panel or panel slice. -/
theorem panel_contacts {B : Cell} {A : Source B} {ι : Type} {S : ι → Segment}
    {V : Finset ι} {d : ℕ} {C : Set Cell} (hc : C ∈ A.U)
    (side : ∀ s : Segment, points s ⊆ frontier (area C) →
      (contacts S V s).card ≤ 18 * (d + 2)) :
    ∃ J : Finset ι, J ⊆ V ∧ J.card ≤ 144 * (d + 2) ∧
      ∀ i ∈ V, (points (S i) ∩ frontier (area C)).Nonempty → i ∈ J := by
  have region := A.region C hc
  rw [← region] at side ⊢
  obtain ⟨J, sub, count, all⟩ := motion_contacts (A.valid C hc) side
  refine ⟨J, sub, count.trans ?_, all⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end Lax610153Proofs
