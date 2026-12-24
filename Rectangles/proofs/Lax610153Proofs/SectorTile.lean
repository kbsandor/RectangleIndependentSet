import Lax610153.Sectors
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors

private theorem edge_offset_closed (I : Interval ℝ) (a : Bool) {u : ℝ}
    (hu : u ∈ Set.Icc 0 (I.hi - I.lo)) :
    offset (edge I a) u a ∈ Set.Icc I.lo I.hi := by
  cases a <;> simp only [edge, offset, Bool.false_eq_true, if_false, if_true,
    Set.mem_Icc] at hu ⊢ <;> constructor <;> linarith [hu.1, hu.2]

private theorem edge_offset_open (I : Interval ℝ) (a : Bool) {u : ℝ}
    (hu : u ∈ Set.Ioo 0 (I.hi - I.lo)) :
    offset (edge I a) u a ∈ Set.Ioo I.lo I.hi := by
  cases a <;> simp only [edge, offset, Bool.false_eq_true, if_false, if_true,
    Set.mem_Ioo] at hu ⊢ <;> constructor <;> linarith [hu.1, hu.2]

private theorem edge_closed (I : Interval ℝ) (a : Bool) (h : I.lo < I.hi) :
    edge I a ∈ Set.Icc I.lo I.hi := by
  cases a
  · exact ⟨h.le, le_rfl⟩
  · exact ⟨le_rfl, h.le⟩

private theorem edge_not_open (I : Interval ℝ) (a : Bool) :
    edge I a ∉ Set.Ioo I.lo I.hi := by
  intro h
  cases a
  · exact lt_irrefl _ h.2
  · exact lt_irrefl _ h.1

/-- Each tile corner has the two required wall branches. -/
theorem tile_sector {B R : Box ℝ} {W : Region} (t : Tile B W R) (d : Dir) :
    Sector W (corner R d) d := by
  refine ⟨⟨R.x.hi - R.x.lo, sub_pos.mpr t.size.1, ?_⟩,
    ⟨R.y.hi - R.y.lo, sub_pos.mpr t.size.2, ?_⟩⟩
  · intro u hu
    apply t.sides
    exact ⟨⟨edge_offset_closed R.x d.1 hu, edge_closed R.y d.2 t.size.2⟩,
      fun h => edge_not_open R.y d.2 h.2⟩
  · intro u hu
    apply t.sides
    exact ⟨⟨edge_closed R.x d.1 t.size.1, edge_offset_closed R.y d.2 hu⟩,
      fun h => edge_not_open R.x d.1 h.1⟩

private theorem between_offsets {I : Interval ℝ} {p t u : ℝ} (a : Bool)
    (hp : p ∈ Set.Icc I.lo I.hi) (ht : offset p t a ∈ Set.Icc I.lo I.hi)
    (hu : 0 < u) (hut : u < t) :
    offset p u a ∈ Set.Ioo I.lo I.hi := by
  cases a <;> simp only [offset, Bool.false_eq_true, if_false, if_true,
    Set.mem_Icc, Set.mem_Ioo] at hp ht ⊢ <;> constructor <;>
    linarith [hp.1, hp.2, ht.1, ht.2]

private theorem edge_of_forced_boundary {I : Interval ℝ} {p t : ℝ} (a : Bool)
    (hp : p ∈ Set.Icc I.lo I.hi) (ht : offset p t a ∈ Set.Icc I.lo I.hi)
    (pos : 0 < t) (hn : p ∉ Set.Ioo I.lo I.hi) : edge I a = p := by
  cases a
  · change I.hi = p
    by_contra h
    change I.lo ≤ p - t ∧ p - t ≤ I.hi at ht
    exact hn ⟨by linarith [ht.1], lt_of_le_of_ne hp.2 (Ne.symm h)⟩
  · change I.lo = p
    by_contra h
    change I.lo ≤ p + t ∧ p + t ≤ I.hi at ht
    exact hn ⟨lt_of_le_of_ne hp.1 h, by linarith [ht.2]⟩

private theorem abs_offset_sub (p : ℝ) (a : Bool) {u : ℝ} (hu : 0 ≤ u) :
    |offset p u a - p| = u := by
  cases a
  · rw [show offset p u false - p = -u by simp [offset], abs_neg, abs_of_nonneg hu]
  · rw [show offset p u true - p = u by simp [offset], abs_of_nonneg hu]

/-- Close enough to a point, every tile meeting the neighborhood contains the point. -/
private theorem close_tiles_contain {B : Box ℝ} {W : Region} {p : Point}
    (t : Tiled B W) : ∃ ε : ℝ, 0 < ε ∧ ∀ (R : Box ℝ), Tile B W R →
      ∀ q ∈ Metric.ball p ε, q ∈ boxSet R → p ∈ boxSet R := by
  classical
  let bad : Set (Box ℝ) := {R | Tile B W R ∧ p ∉ boxSet R}
  have hbad : bad.Finite := t.finite.subset fun _ h => h.1
  have closed : IsClosed (⋃ R ∈ bad, boxSet R) :=
    hbad.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have hp : p ∈ (⋃ R ∈ bad, boxSet R)ᶜ := by
    intro hit
    obtain ⟨R, hR, hp⟩ := Set.mem_iUnion₂.mp hit
    exact hR.2 hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p hp
  refine ⟨ε, hε, ?_⟩
  intro R hR q hq hqR
  by_contra h
  exact (hball hq) (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, h⟩, hqR⟩)

/-- Overlapping inward quadrants force equal tiles by disjointness of interiors. -/
private theorem tile_corner_unique {B R S : Box ℝ} {W : Region} {p : Point}
    {d : Dir} (t : Tiled B W) (hR : Tile B W R) (hS : Tile B W S)
    (r : corner R d = p) (s : corner S d = p) : S = R := by
  by_contra ne
  let wR := min (R.x.hi - R.x.lo) (R.y.hi - R.y.lo)
  let wS := min (S.x.hi - S.x.lo) (S.y.hi - S.y.lo)
  let u := min wR wS / 2
  have wr : 0 < wR := lt_min (sub_pos.mpr hR.size.1) (sub_pos.mpr hR.size.2)
  have ws : 0 < wS := lt_min (sub_pos.mpr hS.size.1) (sub_pos.mpr hS.size.2)
  have pos : 0 < min wR wS := lt_min wr ws
  have hu : 0 < u := half_pos pos
  have ur : u < wR := (half_lt_self pos).trans_le (min_le_left _ _)
  have us : u < wS := (half_lt_self pos).trans_le (min_le_right _ _)
  let q : Point := (offset p.1 u d.1, offset p.2 u d.2)
  have hr : q ∈ openBox R := by
    simp only [q, ← r, corner]
    exact ⟨edge_offset_open R.x d.1 ⟨hu, ur.trans_le (min_le_left _ _)⟩,
      edge_offset_open R.y d.2 ⟨hu, ur.trans_le (min_le_right _ _)⟩⟩
  have hs : q ∈ openBox S := by
    simp only [q, ← s, corner]
    exact ⟨edge_offset_open S.x d.1 ⟨hu, us.trans_le (min_le_left _ _)⟩,
      edge_offset_open S.y d.2 ⟨hu, us.trans_le (min_le_right _ _)⟩⟩
  exact Set.disjoint_left.mp (t.disjoint hS hR ne) hs hr

/-- A pair of perpendicular wall branches determines exactly one tile in its quadrant. -/
theorem sector_tile {B : Box ℝ} {W : Region} {p : Point} {d : Dir}
    (t : Tiled B W) (sub : W ⊆ boxSet B) (s : Sector W p d) :
    ∃! R, Tile B W R ∧ corner R d = p := by
  obtain ⟨⟨tx, htx, hx⟩, ⟨ty, hty, hy⟩⟩ := s
  obtain ⟨ε, hε, near⟩ := close_tiles_contain (p := p) t
  let m := min ε (min tx ty)
  have hm : 0 < m := lt_min hε (lt_min htx hty)
  let u := m / 2
  have hu : 0 < u := half_pos hm
  have um : u < m := half_lt_self hm
  have ux : u ≤ tx := um.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have uy : u ≤ ty := um.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let q : Point := (offset p.1 u d.1, offset p.2 u d.2)
  have qx := sub (hx u ⟨hu.le, ux⟩)
  have qy := sub (hy u ⟨hu.le, uy⟩)
  have hq : q ∈ boxSet B := ⟨qx.1, qy.2⟩
  have hball : q ∈ Metric.ball p ε := by
    change dist q p < ε
    simpa [q, Prod.dist_eq, Real.dist_eq, abs_offset_sub _ _ hu.le] using
      um.trans_le (min_le_left ε (min tx ty))
  obtain ⟨R, hR, hqR⟩ := t.cover q hq
  have hpR := near R hR q hball hqR
  have half : 0 < u / 2 := half_pos hu
  have less : u / 2 < u := half_lt_self hu
  have xin := between_offsets d.1 hpR.1 hqR.1 half less
  have yin := between_offsets d.2 hpR.2 hqR.2 half less
  have xf : p.1 ∉ Set.Ioo R.x.lo R.x.hi := by
    intro xp
    exact Set.disjoint_left.mp hR.empty
      (show shift p true d.2 (u / 2) ∈ openBox R from ⟨xp, yin⟩)
      (hy (u / 2) ⟨half.le, less.le.trans uy⟩)
  have yf : p.2 ∉ Set.Ioo R.y.lo R.y.hi := by
    intro yp
    exact Set.disjoint_left.mp hR.empty
      (show shift p false d.1 (u / 2) ∈ openBox R from ⟨xin, yp⟩)
      (hx (u / 2) ⟨half.le, less.le.trans ux⟩)
  have eq : corner R d = p := Prod.ext
    (edge_of_forced_boundary d.1 hpR.1 hqR.1 hu xf)
    (edge_of_forced_boundary d.2 hpR.2 hqR.2 hu yf)
  exact ⟨R, ⟨hR, eq⟩, fun S hS => tile_corner_unique t hR hS.1 eq hS.2⟩

end Lax610153Proofs
