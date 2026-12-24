import Lax610153.Arms
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas Lax610153.Patterns
open Lax610153.Panels Lax610153.Orders Lax610153.Banks Lax610153.Arms

variable {B R : Cell} {W : Region} {p : Point} {v : Bool}

private theorem box_coords (R : Cell) (p : Point) (v : Bool) :
    p ∈ boxSet R ↔
      coord p v ∈ Set.Icc (normalAxis R v).lo (normalAxis R v).hi ∧
      coord p (!v) ∈ Set.Icc (normalAxis R (!v)).lo (normalAxis R (!v)).hi := by
  cases v
  · exact and_comm
  · rfl

private theorem open_coords (R : Cell) (p : Point) (v : Bool) :
    p ∈ openBox R ↔
      coord p v ∈ Set.Ioo (normalAxis R v).lo (normalAxis R v).hi ∧
      coord p (!v) ∈ Set.Ioo (normalAxis R (!v)).lo (normalAxis R (!v)).hi := by
  cases v
  · exact and_comm
  · rfl

private theorem normal_shift_fixed (p : Point) (v a : Bool) (u : ℝ) :
    coord (shift p v a u) v = coord p v := by
  cases v <;> rfl

private theorem tangent_shifted (p : Point) (v a : Bool) (u : ℝ) :
    coord (shift p v a u) (!v) = offset (coord p (!v)) u a := by
  cases v <;> rfl

private theorem normal_shifted (p : Point) (v a : Bool) (u : ℝ) :
    coord (shift p (!v) a u) v = offset (coord p v) u a := by
  cases v <;> rfl

private theorem boundary_edge {I : Interval ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc I.lo I.hi) (hn : x ∉ Set.Ioo I.lo I.hi) :
    ∃ a, edge I a = x := by
  rcases hx.1.lt_or_eq with lt | eq
  · exact ⟨false, (hx.2.lt_or_eq.resolve_left (fun gt => hn ⟨lt, gt⟩)).symm⟩
  · exact ⟨true, eq⟩

private theorem offset_edge_open (I : Interval ℝ) (a : Bool) {u : ℝ}
    (hu : 0 < u) (less : u < I.hi - I.lo) :
    offset (edge I a) u a ∈ Set.Ioo I.lo I.hi := by
  cases a <;> simp only [edge, offset, Bool.false_eq_true, if_false, if_true,
    Set.mem_Ioo] <;> constructor <;> linarith

/-- A tile incident to a wall point with both axial branches stays on one bank. -/
theorem through_bank (t : Tile B W R) (hp : p ∈ boxSet R)
    (both : ∀ b, Branch W p v b) : ∃ a, BankTile R p v a := by
  have wall : p ∈ W := by
    obtain ⟨u, hu, h⟩ := both true
    have h0 := h 0 ⟨le_rfl, hu.le⟩
    simpa [shift, offset] using h0
  have hx := (box_coords R p v).mp hp
  have nopen : coord p v ∉ Set.Ioo (normalAxis R v).lo (normalAxis R v).hi := by
    intro ninterior
    have aopen : coord p (!v) ∉
        Set.Ioo (normalAxis R (!v)).lo (normalAxis R (!v)).hi :=
      fun hinterior => Set.disjoint_left.mp t.empty
        ((open_coords R p v).mpr ⟨ninterior, hinterior⟩) wall
    obtain ⟨a, ea⟩ := boundary_edge hx.2 aopen
    obtain ⟨s, hs, alongWall⟩ := both a
    let I := normalAxis R (!v)
    have gap : 0 < I.hi - I.lo := by
      cases v
      · exact sub_pos.mpr t.size.1
      · exact sub_pos.mpr t.size.2
    let u := min s (I.hi - I.lo) / 2
    have pos : 0 < min s (I.hi - I.lo) := lt_min hs gap
    have hu : 0 < u := half_pos pos
    have upper : u < min s (I.hi - I.lo) := half_lt_self pos
    have qopen : shift p v a u ∈ openBox R := by
      apply (open_coords R _ v).mpr
      rw [normal_shift_fixed, tangent_shifted, ← ea]
      exact ⟨ninterior, offset_edge_open I a hu (upper.trans_le (min_le_right _ _))⟩
    exact Set.disjoint_left.mp t.empty qopen (alongWall u ⟨hu.le,
      upper.le.trans (min_le_left _ _)⟩)
  obtain ⟨a, ea⟩ := boundary_edge hx.1 nopen
  exact ⟨a, hp, ea⟩

private theorem offset_distance (p : Point) (v a : Bool) {u : ℝ} (hu : 0 ≤ u) :
    dist (shift p v a u) p = u := by
  have abs_sub (x : ℝ) : |offset x u a - x| = u := by
    cases a
    · rw [show offset x u false - x = -u by simp [offset], abs_neg, abs_of_nonneg hu]
    · rw [show offset x u true - x = u by simp [offset], abs_of_nonneg hu]
  cases v
  · change max (dist (offset p.1 u a) p.1) (dist p.2 p.2) = u
    rw [Real.dist_eq, abs_sub, dist_self, max_eq_left hu]
  · change max (dist p.1 p.1) (dist (offset p.2 u a) p.2) = u
    rw [dist_self, Real.dist_eq, abs_sub, max_eq_right hu]

/-- Each bank at an interior wall point has a tile incident from that side. -/
theorem bank_cover (tiles : Tiled B W) (inside : p ∈ openBox B)
    (both : ∀ b, Branch W p v b) (a : Bool) : ∃ R, Tile B W R ∧ BankTile R p v a := by
  classical
  let bad : Set Cell := {R | Tile B W R ∧ p ∉ boxSet R}
  have hbad : bad.Finite := tiles.finite.subset fun _ hR => hR.1
  have closed : IsClosed (⋃ R ∈ bad, boxSet R) :=
    hbad.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have hp : p ∈ (⋃ R ∈ bad, boxSet R)ᶜ := by
    intro hit
    obtain ⟨R, hR, hpR⟩ := Set.mem_iUnion₂.mp hit
    exact hR.2 hpR
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl p hp
  let I := normalAxis B v
  have frame := (open_coords B p v).mp inside
  let w := if a then I.hi - coord p v else coord p v - I.lo
  have wpos : 0 < w := by
    cases a
    · exact sub_pos.mpr frame.1.1
    · exact sub_pos.mpr frame.1.2
  let u := min ε w / 2
  let q := shift p (!v) a u
  have pos : 0 < min ε w := lt_min hε wpos
  have hu : 0 < u := half_pos pos
  have less : u < min ε w := half_lt_self pos
  have room : u < w := less.trans_le (min_le_right _ _)
  have qin : q ∈ boxSet B := by
    apply (box_coords B q v).mpr
    refine ⟨?_, ?_⟩
    · change coord (shift p (!v) a u) v ∈ Set.Icc I.lo I.hi
      rw [normal_shifted]
      have hx : I.lo < coord p v ∧ coord p v < I.hi := frame.1
      cases a <;> simp only [w, offset, Bool.false_eq_true, if_false, if_true,
        Set.mem_Icc] at room ⊢ <;> constructor <;> linarith [hx.1, hx.2]
    · exact Set.Ioo_subset_Icc_self <| by simpa only [q, normal_shift_fixed] using frame.2
  have qball : q ∈ Metric.ball p ε := by
    change dist (shift p (!v) a u) p < ε
    rw [offset_distance p (!v) a hu.le]
    exact less.trans_le (min_le_left _ _)
  obtain ⟨R, hR, hqR⟩ := tiles.cover q qin
  have hpR : p ∈ boxSet R := by
    by_contra h
    exact (hball qball) (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, h⟩, hqR⟩)
  obtain ⟨b, hb⟩ := through_bank hR hpR both
  have h := (box_coords R q v).mp hqR |>.1
  change coord (shift p (!v) a u) v ∈ _ at h
  rw [normal_shifted] at h
  have eb := hb.2
  have ba : b = a := by
    cases b <;> cases a
    · rfl
    · simp only [offset, if_true, Set.mem_Icc] at h
      change (normalAxis R v).hi = coord p v at eb
      linarith [h.2]
    · simp only [offset, Bool.false_eq_true, if_false, Set.mem_Icc] at h
      change (normalAxis R v).lo = coord p v at eb
      linarith [h.1]
    · rfl
  exact ⟨R, hR, ba ▸ hb⟩

end Lax610153Proofs
