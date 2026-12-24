import Lax610153.Arms
import Lax610153Proofs.SectorTiles
import Lax610153Proofs.Classification

/-!
# Tiles on the same side of a line
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Arms

variable {B R Q : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {p : Point} {v a : Bool}

private theorem interval_overlap {I J : Interval ℝ} (hi : I.lo < I.hi) (hj : J.lo < J.hi)
    (hij : I.lo < J.hi) (hji : J.lo < I.hi) :
    ∃ x, x ∈ Set.Ioo I.lo I.hi ∧ x ∈ Set.Ioo J.lo J.hi := by
  obtain ⟨x, hx₁, hx₂⟩ := exists_between (max_lt_iff.mpr ⟨lt_min hi hij, lt_min hji hj⟩)
  exact ⟨x, ⟨(le_max_left _ _).trans_lt hx₁, hx₂.trans_le (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans_lt hx₁, hx₂.trans_le (min_le_right _ _)⟩⟩

private theorem same_edge_overlap {I J : Interval ℝ} (hi : I.lo < I.hi) (hj : J.lo < J.hi)
    (a : Bool) (he : edge I a = edge J a) :
    ∃ x, x ∈ Set.Ioo I.lo I.hi ∧ x ∈ Set.Ioo J.lo J.hi := by
  cases a
  · change I.hi = J.hi at he
    exact interval_overlap hi hj (he ▸ hi) (he.symm ▸ hj)
  · change I.lo = J.lo at he
    exact interval_overlap hi hj (he.symm ▸ hj) (he ▸ hi)

private theorem edge_of_noninterior {I : Interval ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc I.lo I.hi) (off : x ∉ Set.Ioo I.lo I.hi) :
    ∃ b, edge I b = x := by
  rcases hx.1.eq_or_lt with eq | hl
  · exact ⟨true, eq⟩
  rcases hx.2.eq_or_lt with eq | hh
  · exact ⟨false, eq.symm⟩
  exact (off ⟨hl, hh⟩).elim

private theorem one_bank_corner (sr : proper R) (sq : proper Q)
    (apart : Disjoint (openBox R) (openBox Q)) (r : BankTile R p v a) (q : BankTile Q p v a) :
    ∃ d, corner R d = p := by
  obtain ⟨pr, er⟩ := r
  obtain ⟨pq, eq⟩ := q
  cases v
  · change edge R.y a = p.2 at er
    change edge Q.y a = p.2 at eq
    obtain ⟨y, yr, yq⟩ := same_edge_overlap sr.2 sq.2 a (er.trans eq.symm)
    have ox : p.1 ∉ Set.Ioo R.x.lo R.x.hi := by
      intro px
      obtain ⟨x, xr, xq⟩ := interval_overlap sr.1 sq.1 (px.1.trans_le pq.1.2) (pq.1.1.trans_lt px.2)
      exact Set.disjoint_left.mp apart (show (x, y) ∈ openBox R from ⟨xr, yr⟩) ⟨xq, yq⟩
    obtain ⟨b, hb⟩ := edge_of_noninterior pr.1 ox
    exact ⟨(b, a), Prod.ext hb er⟩
  · change edge R.x a = p.1 at er
    change edge Q.x a = p.1 at eq
    obtain ⟨x, xr, xq⟩ := same_edge_overlap sr.1 sq.1 a (er.trans eq.symm)
    have oy : p.2 ∉ Set.Ioo R.y.lo R.y.hi := by
      intro py
      obtain ⟨y, yr, yq⟩ := interval_overlap sr.2 sq.2 (py.1.trans_le pq.2.2) (pq.2.1.trans_lt py.2)
      exact Set.disjoint_left.mp apart (show (x, y) ∈ openBox R from ⟨xr, yr⟩) ⟨xq, yq⟩
    obtain ⟨b, hb⟩ := edge_of_noninterior pr.2 oy
    exact ⟨(a, b), Prod.ext er hb⟩

theorem bank_corners (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F)
    (ne : R ≠ Q) (r : BankTile R p v a) (q : BankTile Q p v a) :
    (∃ d, corner R d = p) ∧ ∃ e, corner Q e = p := by
  have tr := (c.tiles R).mp hr
  have tq := (c.tiles Q).mp hq
  have apart := tiles_disjoint B (walls B D E) tr tq ne
  exact ⟨one_bank_corner tr.size tq.size apart r q, one_bank_corner tq.size tr.size apart.symm q r⟩

theorem corner_bank (r : proper R) (d : Dir) (v : Bool) :
    BankTile R (corner R d) v (sign d v) := by
  refine ⟨?_, ?_⟩
  · have edge_mem {I : Interval ℝ} (h : I.lo ≤ I.hi) (a : Bool) :
        edge I a ∈ Set.Icc I.lo I.hi := by
      cases a <;> simp [edge, h]
    exact ⟨edge_mem r.1.le d.1, edge_mem r.2.le d.2⟩
  · cases v <;> rfl

theorem bank_faces {i : Rod} {x : ℝ} (h : BankTile R (along i.bar x) i.bar.vertical a) :
    Faces R i := by
  refine ⟨a, h.2.trans ?_⟩
  cases dir : i.bar.vertical <;> simp [coord, along, dir]

end Lax610153Proofs
