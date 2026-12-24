import Lax610153.Tiling
import Lax610153Proofs.Span
import Lax610153Proofs.BoxOverlap

namespace Lax610153Proofs

open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines
open Lax610153.Regions Lax610153.Definitions Lax610153.Ranking

private theorem endpoint_mem {a b t : ℝ} (hab : a ≤ b) (h : t = a ∨ t = b) :
    t ∈ Set.Icc a b := by
  rcases h with rfl | rfl
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩

private theorem eq_endpoint {a b t : ℝ} (h : t ∈ Set.Icc a b) (ho : t ∉ Set.Ioo a b) :
    t = a ∨ t = b := by
  rcases eq_or_lt_of_le h.1 with heq | hlt
  · exact Or.inl heq.symm
  · exact Or.inr (le_antisymm h.2 (le_of_not_gt fun hgt => ho ⟨hlt, hgt⟩))

theorem touched_sides {B R : Box ℝ} {W : Region} (hw : IsClosed W) (hf : rim B ⊆ W)
    (hn : NoEnds B W) (hp : proper R) (sub : boxSet R ⊆ boxSet B)
    (clear : Disjoint (openBox R) W)
    (vert : ∀ x : ℝ, x = R.x.lo ∨ x = R.x.hi →
      ∃ y ∈ Set.Ioo R.y.lo R.y.hi, (x, y) ∈ W)
    (horiz : ∀ y : ℝ, y = R.y.lo ∨ y = R.y.hi →
      ∃ x ∈ Set.Ioo R.x.lo R.x.hi, (x, y) ∈ W) : rim R ⊆ W := by
  have low : (R.x.lo, R.y.lo) ∈ boxSet B := sub ⟨⟨le_rfl, hp.1.le⟩, ⟨le_rfl, hp.2.le⟩⟩
  have high : (R.x.hi, R.y.hi) ∈ boxSet B := sub ⟨⟨hp.1.le, le_rfl⟩, ⟨hp.2.le, le_rfl⟩⟩
  have inX : Set.Ioo R.x.lo R.x.hi ⊆ Set.Ioo B.x.lo B.x.hi :=
    fun _ hx => ⟨low.1.1.trans_lt hx.1, hx.2.trans_le high.1.2⟩
  have inY : Set.Ioo R.y.lo R.y.hi ⊆ Set.Ioo B.y.lo B.y.hi :=
    fun _ hy => ⟨low.2.1.trans_lt hy.1, hy.2.trans_le high.2.2⟩
  have acrossX {x : ℝ} (hx : x = R.x.lo ∨ x = R.x.hi) :
      ∀ y ∈ Set.Icc R.y.lo R.y.hi, (x, y) ∈ W := by
    by_cases hxB : x ∈ Set.Ioo B.x.lo B.x.hi
    · apply side_spans hw (vert x hx)
      intro y hy hwall
      rcases hn (x, y) ⟨hxB, inY hy⟩ hwall with hcross | halong
      · obtain ⟨l, r, hl, hr, hline⟩ := hcross
        obtain ⟨t, ht, htr⟩ := framed_interval_side hp.1 hx hl hr
        have hinside : (t, y) ∈ openBox R := ⟨ht, hy⟩
        exact (Set.disjoint_left.mp clear hinside (hline t htr)).elim
      · exact halong
    · intro y hy
      exact hf ⟨sub ⟨endpoint_mem hp.1.le hx, hy⟩, fun h => hxB h.1⟩
  have acrossY {y : ℝ} (hy : y = R.y.lo ∨ y = R.y.hi) :
      ∀ x ∈ Set.Icc R.x.lo R.x.hi, (x, y) ∈ W := by
    by_cases hyB : y ∈ Set.Ioo B.y.lo B.y.hi
    · let swapped : Region := Prod.swap ⁻¹' W
      have hclosed : IsClosed swapped := hw.preimage continuous_swap
      have htouch : ∃ x ∈ Set.Ioo R.x.lo R.x.hi, (y, x) ∈ swapped := horiz y hy
      apply side_spans hclosed htouch
      intro x hx hwall
      rcases hn (x, y) ⟨inX hx, hyB⟩ hwall with halong | hcross
      · exact halong
      · obtain ⟨l, r, hl, hr, hline⟩ := hcross
        obtain ⟨t, ht, htr⟩ := framed_interval_side hp.2 hy hl hr
        have hinside : (x, t) ∈ openBox R := ⟨hx, ht⟩
        exact (Set.disjoint_left.mp clear hinside (hline t htr)).elim
    · intro x hx
      exact hf ⟨sub ⟨hx, endpoint_mem hp.2.le hy⟩, fun h => hyB h.2⟩
  rintro ⟨x, y⟩ hpR
  by_cases hx : x ∈ Set.Ioo R.x.lo R.x.hi
  · exact acrossY (eq_endpoint hpR.1.2 fun hy => hpR.2 ⟨hx, hy⟩) x hpR.1.1
  · exact acrossX (eq_endpoint hpR.1.1 hx) y hpR.1.2

end Lax610153Proofs
