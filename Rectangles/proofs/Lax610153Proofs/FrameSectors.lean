import Lax610153.Sectors
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

private theorem frame_closed_edge (I : Interval ℝ) (a : Bool) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (I.hi - I.lo)) :
    offset (edge I a) s a ∈ Set.Icc I.lo I.hi := by
  obtain ⟨hs₀, hs₁⟩ := hs
  cases a <;> simp only [edge, offset, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨by linarith, by linarith⟩

private theorem frame_edge_closed (I : Interval ℝ) (a : Bool) (size : I.lo < I.hi) :
    edge I a ∈ Set.Icc I.lo I.hi :=
  by simpa [offset] using frame_closed_edge I a (s := 0) ⟨le_rfl, sub_nonneg.mpr size.le⟩

private theorem frame_edge_open (I : Interval ℝ) (a : Bool) :
    edge I a ∉ Set.Ioo I.lo I.hi := by
  cases a <;> simp [edge]

theorem frame_sector {B : Box ℝ} (size : proper B) (D : Set Rod) (E : Set Stroke) (d : Dir) :
    Sector (walls B D E) (corner B d) d := by
  refine ⟨⟨B.x.hi - B.x.lo, sub_pos.mpr size.1, ?_⟩, ⟨B.y.hi - B.y.lo, sub_pos.mpr size.2, ?_⟩⟩
  · intro s hs
    exact Or.inl (Or.inl ⟨⟨frame_closed_edge B.x d.1 hs, frame_edge_closed B.y d.2 size.2⟩,
      fun hp => frame_edge_open B.y d.2 hp.2⟩)
  · intro s hs
    exact Or.inl (Or.inl ⟨⟨frame_edge_closed B.x d.1 size.1, frame_closed_edge B.y d.2 hs⟩,
      fun hp => frame_edge_open B.x d.1 hp.1⟩)

private theorem selected_frame_edge {I J : Interval ℝ} (a : Bool) (size : I.lo < I.hi)
    (lower : J.lo ≤ I.lo) (upper : I.hi ≤ J.hi)
    (boundary : edge I a = J.lo ∨ edge I a = J.hi) :
    edge I a = edge J a := by
  cases a
  · change I.hi = J.lo ∨ I.hi = J.hi at boundary
    exact boundary.resolve_left (ne_of_gt (lower.trans_lt size))
  · change I.lo = J.lo ∨ I.lo = J.hi at boundary
    exact boundary.resolve_right (ne_of_lt (size.trans_le upper))

theorem frame_at_corner {B R : Box ℝ} {D : Set Rod} {E : Set Stroke} {d : Dir}
    (t : Tile B (walls B D E) R) (a : Carrier B D E (corner R d) false none)
    (b : Carrier B D E (corner R d) true none) : corner R d = corner B d := by
  have lo : (R.x.lo, R.y.lo) ∈ boxSet B :=
    t.inside ⟨⟨le_rfl, t.size.1.le⟩, le_rfl, t.size.2.le⟩
  have hi : (R.x.hi, R.y.hi) ∈ boxSet B :=
    t.inside ⟨⟨t.size.1.le, le_rfl⟩, t.size.2.le, le_rfl⟩
  exact Prod.ext (selected_frame_edge d.1 t.size.1 lo.1.1 hi.1.2 b)
    (selected_frame_edge d.2 t.size.2 lo.2.1 hi.2.2 a)

theorem frame_carriers (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (d : Dir) :
    Carrier B D E (corner B d) false none ∧ Carrier B D E (corner B d) true none := by
  obtain ⟨dx, dy⟩ := d
  cases dx <;> cases dy <;> simp [Carrier, corner, edge]

end Lax610153Proofs
