import Lax610153Proofs.ComponentReflex
import Lax610153Proofs.ClipContact
import Lax610153Proofs.Rays

/-!
# Positive frontier segments near a point of a finite rectangle region
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Extensions Lax610153.CellGrid

private noncomputable def endpointClearance (p e : ℝ) : ℝ := if p = e then 1 else |p - e|

private theorem endpointClearance_pos (p e : ℝ) : 0 < endpointClearance p e := by
  by_cases eq : p = e
  · simp [endpointClearance, eq]
  · simpa [endpointClearance, eq] using abs_pos.mpr (sub_ne_zero.mpr eq)

private theorem local_comparison {p e δ t u : ℝ} (h : δ ≤ endpointClearance p e)
    (ht : t ∈ Set.Ioo 0 δ) (hu : u ∈ Set.Ioo 0 δ) (r : Bool) :
    (e ≤ offset p t r ↔ e ≤ offset p u r) ∧ (offset p t r ≤ e ↔ offset p u r ≤ e) := by
  rcases lt_trichotomy p e with lt | eq | gt
  · have gap : δ ≤ e - p := by
      simpa [endpointClearance, lt.ne, abs_of_neg (sub_neg.mpr lt)] using h
    have before {v : ℝ} (hv : v ∈ Set.Ioo 0 δ) : offset p v r < e := by
      cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true] <;>
        linarith [hv.1, hv.2]
    exact ⟨iff_of_false (before ht).not_ge (before hu).not_ge,
      iff_of_true (before ht).le (before hu).le⟩
  · subst e
    cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> constructor <;> intro hh <;> linarith [ht.1, hu.1]
  · have gap : δ ≤ p - e := by
      simpa [endpointClearance, gt.ne.symm, abs_of_pos (sub_pos.mpr gt)] using h
    have after {v : ℝ} (hv : v ∈ Set.Ioo 0 δ) : e < offset p v r := by
      cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true] <;>
        linarith [hv.1, hv.2]
    exact ⟨iff_of_true (after ht).le (after hu).le,
      iff_of_false (after ht).not_ge (after hu).not_ge⟩

private theorem small_radius {n : ℕ} (R : Fin n → ℝ) (pos : ∀ i, 0 < R i)
    {ε : ℝ} (epos : 0 < ε) : ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧ ∀ i, d ≤ R i := by
  classical
  by_cases any : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _, low⟩ := Finset.exists_min_image Finset.univ R any
    exact ⟨min ε (R i), lt_min epos (pos i), min_le_left _ _,
      fun j => (min_le_right _ _).trans (low j (Finset.mem_univ _))⟩
  · exact ⟨ε, epos, le_rfl, fun i => (any ⟨i, Finset.mem_univ _⟩).elim⟩

private theorem quadrant_uniform {R : Region} (reg : IsRegion R) (p : Point)
    {ε : ℝ} (epos : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧ ∀ r u : Bool,
      ∀ x ∈ Set.Ioo 0 d, ∀ y ∈ Set.Ioo 0 d, ∀ x' ∈ Set.Ioo 0 d, ∀ y' ∈ Set.Ioo 0 d,
        ((offset p.1 x r, offset p.2 y u) ∈ R ↔
          (offset p.1 x' r, offset p.2 y' u) ∈ R) := by
  obtain ⟨n, A, _, rfl⟩ := reg
  let gap (i : Fin n) := min
    (min (endpointClearance p.1 (A i).x.lo) (endpointClearance p.1 (A i).x.hi))
    (min (endpointClearance p.2 (A i).y.lo) (endpointClearance p.2 (A i).y.hi))
  obtain ⟨d, dp, de, small⟩ := small_radius gap
    (fun i => lt_min (lt_min (endpointClearance_pos _ _) (endpointClearance_pos _ _))
      (lt_min (endpointClearance_pos _ _) (endpointClearance_pos _ _))) epos
  refine ⟨d, dp, de, ?_⟩
  intro r u x hx y hy x' hx' y' hy'
  simp only [Set.mem_iUnion, boxSet, Set.mem_prod, Set.mem_Icc]
  apply exists_congr
  intro i
  have left := (small i).trans (min_le_left _ _)
  have right := (small i).trans (min_le_right _ _)
  exact and_congr
    (and_congr (local_comparison (left.trans (min_le_left _ _)) hx hx' r).1
      (local_comparison (left.trans (min_le_right _ _)) hx hx' r).2)
    (and_congr (local_comparison (right.trans (min_le_left _ _)) hy hy' u).1
      (local_comparison (right.trans (min_le_right _ _)) hy hy' u).2)

private theorem point_has_side {a b t : ℝ} (ab : a < b) (ht : t ∈ Set.Icc a b) :
    ∃ r : Bool, ∃ d > 0, ∀ v ∈ Set.Ioo 0 d, offset t v r ∈ Set.Icc a b := by
  by_cases more : t < b
  · refine ⟨true, b-t, sub_pos.mpr more, ?_⟩
    rintro v ⟨vp, vlt⟩
    simp only [offset, if_true, Set.mem_Icc]
    exact ⟨by linarith [ht.1], by linarith⟩
  · have eq := le_antisymm ht.2 (le_of_not_gt more)
    subst t
    refine ⟨false, b-a, sub_pos.mpr ab, ?_⟩
    rintro v ⟨vp, vlt⟩
    simp only [offset, Bool.false_eq_true, if_false, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

private theorem present_quadrant {R : Region} (reg : IsRegion R) {p : Point} (hp : p ∈ R) :
    ∃ r u : Bool, quadrant R p r u := by
  obtain ⟨n, A, properA, rfl⟩ := reg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  obtain ⟨r, x, xp, alongX⟩ := point_has_side (properA i).1 hi.1
  obtain ⟨u, y, yp, alongY⟩ := point_has_side (properA i).2 hi.2
  refine ⟨r, u, min x y, lt_min xp yp, ?_⟩
  intro a ha b hb
  exact Set.mem_iUnion.mpr ⟨i, alongX a ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩,
    alongY b ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩⟩

private theorem quadrant_transition (A : Bool → Bool → Prop)
    (some : ∃ r u, A r u) (notAll : ¬∀ r u, A r u) :
    (∃ r u, A r u ∧ ¬ A (!r) u) ∨ (∃ r u, A r u ∧ ¬ A r (!u)) := by
  classical
  by_contra none
  have across (r u : Bool) (h : A r u) : A (!r) u := by
    by_contra out
    exact none (Or.inl ⟨r, u, h, out⟩)
  have up (r u : Bool) (h : A r u) : A r (!u) := by
    by_contra out
    exact none (Or.inr ⟨r, u, h, out⟩)
  obtain ⟨r, u, h⟩ := some
  have one := across r u h
  have two := up r u h
  have three := up (!r) u one
  apply notAll
  intro v w
  cases r <;> cases u <;> cases v <;> cases w <;> simp_all

private def nearPoint (p : Point) (vertical r u : Bool) (a b : ℝ) : Point :=
  if vertical then (offset p.1 a r, offset p.2 b u)
  else (offset p.1 b u, offset p.2 a r)

private theorem offset_dist (p : ℝ) (r : Bool) {t : ℝ} (ht : 0 ≤ t) :
    dist (offset p t r) p = t := by
  rw [Real.dist_eq]
  cases r
  · rw [show offset p t false - p = -t by simp [offset], abs_neg, abs_of_nonneg ht]
  · rw [show offset p t true - p = t by simp [offset], abs_of_nonneg ht]

private theorem near_normal_dist (p : Point) (v r u : Bool) {a : ℝ} (b : ℝ) (ha : 0 ≤ a) :
    dist (nearPoint p v r u a b) (nearPoint p v r u 0 b) = a := by
  cases v
  · change max (dist (offset p.1 b u) (offset p.1 b u))
      (dist (offset p.2 a r) (offset p.2 0 r)) = a
    simp only [dist_self, show offset p.2 0 r = p.2 by simp [offset], offset_dist p.2 r ha]
    exact max_eq_right ha
  · change max (dist (offset p.1 a r) (offset p.1 0 r))
      (dist (offset p.2 b u) (offset p.2 b u)) = a
    simp only [dist_self, show offset p.1 0 r = p.1 by simp [offset], offset_dist p.1 r ha]
    exact max_eq_left ha

private theorem near_tangent_dist (p : Point) (v r u : Bool) {b : ℝ} (hb : 0 ≤ b) :
    dist (nearPoint p v r u 0 b) p = b := by
  cases v
  · change max (dist (offset p.1 b u) p.1) (dist (offset p.2 0 r) p.2) = b
    rw [offset_dist p.1 u hb, offset_dist p.2 r le_rfl, max_eq_left hb]
  · change max (dist (offset p.1 0 r) p.1) (dist (offset p.2 b u) p.2) = b
    rw [offset_dist p.1 r le_rfl, offset_dist p.2 u hb, max_eq_right hb]

private theorem segment_on_transition {R U : Region} {p : Point} {d : ℝ}
    (dp : 0 < d) (near : Metric.ball p d ⊆ U) (v r u : Bool)
    (filled : ∀ a ∈ Set.Ioo 0 d, ∀ b ∈ Set.Ioo 0 d, nearPoint p v r u a b ∈ R)
    (emptySide : ∀ a ∈ Set.Ioo 0 d, ∀ b ∈ Set.Ioo 0 d, nearPoint p v (!r) u a b ∉ R) :
    ∃ s : Segment, points s ⊆ frontier R ∩ U := by
  have rim {b : ℝ} (hb : b ∈ Set.Ioo 0 d) : nearPoint p v r u 0 b ∈ frontier R ∩ U := by
    refine ⟨⟨?_, ?_⟩, near ?_⟩
    · apply Metric.mem_closure_iff.mpr
      intro ε epos
      obtain ⟨a, apos, room⟩ := exists_between (lt_min dp epos)
      exact ⟨_, filled a ⟨apos, room.trans_le (min_le_left _ _)⟩ b hb,
        by rw [dist_comm, near_normal_dist p v r u b apos.le]; exact room.trans_le (min_le_right _ _)⟩
    · intro inside
      obtain ⟨ε, epos, room⟩ := Metric.isOpen_iff.mp isOpen_interior _ inside
      obtain ⟨a, apos, small⟩ := exists_between (lt_min dp epos)
      have same : nearPoint p v (!r) u 0 b = nearPoint p v r u 0 b := by
        cases v <;> simp [nearPoint, offset]
      have atBall : nearPoint p v (!r) u a b ∈ Metric.ball (nearPoint p v r u 0 b) ε := by
        rw [Metric.mem_ball, ← same, near_normal_dist p v (!r) u b apos.le]
        exact small.trans_le (min_le_right _ _)
      exact emptySide a ⟨apos, small.trans_le (min_le_left _ _)⟩ b hb
        (interior_subset (room atBall))
    · rw [Metric.mem_ball, near_tangent_dist p v r u hb.1.le]
      exact hb.2
  let t := if v then p.2 else p.1
  let n := if v then p.1 else p.2
  let lo := if u then t + d/3 else t - 2*d/3
  let hi := if u then t + 2*d/3 else t - d/3
  have lt : lo < hi := by
    cases u <;> simp [lo, hi] <;> linarith
  let s : Segment := ⟨v, lo, hi, n, lt⟩
  refine ⟨s, ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := on_rod hz
  have bounds : x ∈ Set.Icc lo hi := hx
  let b := if u then x - t else t - x
  have bRange : b ∈ Set.Ioo 0 d := by
    rcases bounds with ⟨low, high⟩
    cases u <;> simp only [b, lo, hi, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] at low high ⊢ <;>
      constructor <;> linarith
  have eq : nearPoint p v r u 0 b = along s x := by
    cases v <;> cases u <;> simp [nearPoint, along, s, offset, b, n, t]
  exact eq ▸ rim bRange

/-- Every neighborhood of a frontier point of a finite rectangle region
contains a positive horizontal or vertical frontier segment. -/
theorem region_frontier_segment {R U : Region} (reg : IsRegion R) (openU : IsOpen U)
    {p : Point} (atFront : p ∈ frontier R) (atU : p ∈ U) :
    ∃ s : Segment, points s ⊆ frontier R ∩ U := by
  classical
  have closed : IsClosed R := by
    obtain ⟨n, A, _, rfl⟩ := reg
    exact isClosed_iUnion_of_finite (fun i => isClosed_Icc.prod isClosed_Icc)
  have hp : p ∈ R := closed.closure_eq ▸ atFront.1
  obtain ⟨ε, ep, within⟩ := Metric.isOpen_iff.mp openU p atU
  obtain ⟨d, dp, de, stable⟩ := quadrant_uniform reg p ep
  have near : Metric.ball p d ⊆ U := fun _ h => within (h.trans_le de)
  have full {r u : Bool} (filled : quadrant R p r u) (a : ℝ) (ha : a ∈ Set.Ioo 0 d)
      (b : ℝ) (hb : b ∈ Set.Ioo 0 d) : (offset p.1 a r, offset p.2 b u) ∈ R := by
    obtain ⟨q, qp, around⟩ := filled
    obtain ⟨t, tp, tl⟩ := exists_between (lt_min dp qp)
    exact (stable r u a ha b hb t ⟨tp, tl.trans_le (min_le_left _ _)⟩
      t ⟨tp, tl.trans_le (min_le_left _ _)⟩).mpr
      (around t ⟨tp, tl.trans_le (min_le_right _ _)⟩ t ⟨tp, tl.trans_le (min_le_right _ _)⟩)
  have empty {r u : Bool} (absent : ¬quadrant R p r u) (a : ℝ) (ha : a ∈ Set.Ioo 0 d)
      (b : ℝ) (hb : b ∈ Set.Ioo 0 d) : (offset p.1 a r, offset p.2 b u) ∉ R := by
    intro hit
    exact absent ⟨d, dp, fun x hx y hy => (stable r u a ha b hb x hx y hy).mp hit⟩
  have notAll : ¬∀ r u, quadrant R p r u := fun h => atFront.2 ((interior_quadrants closed).mpr h)
  rcases quadrant_transition (fun r u => quadrant R p r u) (present_quadrant reg hp) notAll with
    ⟨r, u, has, lacks⟩ | ⟨r, u, has, lacks⟩
  · exact segment_on_transition dp near true r u (full has) (empty lacks)
  · exact segment_on_transition dp near false u r
      (fun a ha b hb => full has b hb a ha) (fun a ha b hb => empty lacks b hb a ha)

private theorem contact_segment {P Q : Region} {x : Point} (closed : IsClosed P)
    (regionC : IsRegion (closure (connectedComponentIn (interior P ∩ interior Q) x)))
    (hit : (frontier P ∩ interior Q ∩ closure (connectedComponentIn (interior P ∩ interior Q) x)).Nonempty) :
    ∃ s : Segment, points s ⊆
      frontier P ∩ interior Q ∩ closure (connectedComponentIn (interior P ∩ interior Q) x) := by
  let C := connectedComponentIn (interior P ∩ interior Q) x
  have sub : closure C ⊆ P := closure_minimal
    ((connectedComponentIn_subset _ _).trans (Set.inter_subset_left.trans interior_subset)) closed
  obtain ⟨p, ⟨fp, inQ⟩, inC⟩ := hit
  have rim : p ∈ frontier (closure C) :=
    ⟨subset_closure inC, fun hp => fp.2 (interior_mono sub hp)⟩
  obtain ⟨s, seg⟩ := region_frontier_segment regionC isOpen_interior rim inQ
  refine ⟨s, ?_⟩
  intro y hy
  obtain ⟨yf, yq⟩ := seg hy
  have yc : y ∈ closure C := by
    have h : y ∈ closure (closure C) := yf.1
    rwa [isClosed_closure.closure_eq] at h
  have out : y ∉ interior P := by
    intro yp
    have full : y ∈ interior (P ∩ Q) := by rw [interior_inter]; exact ⟨yp, yq⟩
    have c : y ∈ component (P ∩ Q) x := by simpa only [component, interior_inter] using yc
    have here := component_mem full c
    rw [interior_inter] at here
    exact yf.2 (interior_maximal subset_closure
      (isOpen_interior.inter isOpen_interior).connectedComponentIn here)
  exact ⟨⟨⟨subset_closure (sub yc), out⟩, yq⟩, yc⟩

theorem clip_contact_segment {P Q : Region} {x : Point} (hx : x ∈ interior P ∩ interior Q)
    (closed : IsClosed P)
    (regionC : IsRegion (closure (connectedComponentIn (interior P ∩ interior Q) x))) :
    let C := connectedComponentIn (interior P ∩ interior Q) x
    let D := connectedComponentIn (interior Q) x
    C = D ∨ ∃ s : Segment, points s ⊆ frontier P ∩ interior Q ∩ closure C := by
  rcases clip_contact hx with same | hit
  · exact Or.inl same
  · exact Or.inr (contact_segment closed regionC hit)

end Lax610153Proofs
