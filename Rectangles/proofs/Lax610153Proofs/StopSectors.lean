import Lax610153.Sectors
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {w : Stroke}

private theorem shift_forward (w : Stroke) (t : ℝ) :
    shift (stopAt w) w.tip.rod.bar.vertical w.tip.high t = ray w.tip (w.len + t) := by
  cases hv : w.tip.rod.bar.vertical <;> cases hh : w.tip.high <;>
    simp [shift, stopAt, ray, along, position, offset, hv, hh] <;> ring

private theorem shift_backward (w : Stroke) (t : ℝ) :
    shift (stopAt w) w.tip.rod.bar.vertical (!w.tip.high) t = ray w.tip (w.len - t) := by
  cases hv : w.tip.rod.bar.vertical <;> cases hh : w.tip.high <;>
    simp [shift, stopAt, ray, along, position, offset, hv, hh] <;> ring

private theorem stop_backward (hw : w ∈ E) :
    Branch (walls B D E) (stopAt w) w.tip.rod.bar.vertical (!w.tip.high) := by
  refine ⟨w.len, w.pos, fun s hs => ?_⟩
  rw [shift_backward]
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, hw, w.len - s,
    ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, rfl⟩)

private theorem past_rod (hist : Drawn B D E) (hw : w ∈ E) {t : ℝ} (ht : w.len < t) :
    ray w.tip t ∉ extended w.tip.rod E := by
  have pos : 0 < t := w.pos.trans ht
  rintro (rod | extra)
  · have hx := along_mem.mp rod
    cases hh : w.tip.high
    · have h := hx.1
      simp only [position, hh, Bool.false_eq_true, if_false] at h
      linarith
    · have h := hx.2
      simp only [position, hh, if_true] at h
      linarith
  · obtain ⟨v, ⟨hv, hr⟩, u, hu, eq⟩ := Set.mem_iUnion₂.mp extra
    have he := along_injective w.tip.rod.bar (by simpa only [ray, hr] using eq)
    by_cases hh : v.tip.high = w.tip.high
    · have hvw := (drawn_info hist).2.2 hv hw (congrArg₂ Tip.mk hr hh)
      subst v
      have e : u = t := by
        cases hh' : w.tip.high <;> simp only [position, hh', Bool.false_eq_true,
          if_false, if_true] at he <;> linarith
      exact (not_le_of_gt ht) (e ▸ hu.2)
    · have gap := w.tip.rod.bar.length_pos
      have nonneg := hu.1
      cases hw' : w.tip.high <;> cases hv' : v.tip.high <;>
        simp only [hw', hv', position, hr, Bool.false_eq_true, if_false, if_true] at he hh
      · exact hh trivial
      · linarith
      · linarith
      · exact hh trivial

private theorem stop_no_forward (h : Diagram B D) (hist : Drawn B D E) (hw : w ∈ E) :
    ¬ Branch (walls B D E) (stopAt w) w.tip.rod.bar.vertical w.tip.high := by
  rintro ⟨t, ht, hforward⟩
  have he : w.tip.rod ∈ D := (drawn_info hist).2.1 (Set.mem_image_of_mem Stroke.tip hw)
  have through (u : ℝ) (hu : u ∈ Set.Icc 0 (w.len + t)) :
      ray w.tip u ∈ walls B D E := by
    by_cases le : u ≤ w.len
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w, hw, u, ⟨hu.1, le⟩, rfl⟩)
    · have hb := hforward (u - w.len) (show u - w.len ∈ Set.Icc 0 t from
        ⟨sub_nonneg.mpr (le_of_not_ge le), by linarith [hu.2]⟩)
      rw [shift_forward] at hb
      simpa only [add_sub_cancel] using hb
  let a := position w.tip 0
  let b := position w.tip (w.len + t)
  have pos : 0 < w.len + t := add_pos w.pos ht
  have hs : min a b < max a b := by
    apply min_lt_max.mpr
    intro eq
    dsimp [a, b] at eq
    cases hh : w.tip.high <;> simp [position, hh] at eq <;> linarith
  let seg : Segment := ⟨w.tip.rod.bar.vertical, min a b, max a b, w.tip.rod.bar.level, hs⟩
  have spans : ∀ u ∈ Set.Icc 0 (w.len + t), ray w.tip u ∈ points seg := by
    intro u hu
    change along seg (position w.tip u) ∈ points seg
    apply along_mem.mpr
    cases hh : w.tip.high
    · have hba : b ≤ a := by simp [a, b, position, hh, pos.le]
      change position w.tip u ∈ Set.Icc (min a b) (max a b)
      rw [min_eq_right hba, max_eq_left hba]
      simp only [a, b, position, hh, Bool.false_eq_true, if_false, Set.mem_Icc]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · have hab : a ≤ b := by simp [a, b, position, hh, pos.le]
      change position w.tip u ∈ Set.Icc (min a b) (max a b)
      rw [min_eq_left hab, max_eq_right hab]
      simp only [a, b, position, hh, if_true, Set.mem_Icc]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have sub : points seg ⊆ walls B D E := by
    rintro p hp
    obtain ⟨x, hx, rfl⟩ := on_rod hp
    change x ∈ Set.Icc (min a b) (max a b) at hx
    change along w.tip.rod.bar x ∈ walls B D E
    cases hh : w.tip.high
    · have hba : b ≤ a := by simp [a, b, position, hh, pos.le]
      rw [min_eq_right hba, max_eq_left hba] at hx
      simp only [a, b, position, hh, Bool.false_eq_true, if_false] at hx
      have hb := through (w.tip.rod.bar.lo - x) (show _ ∈ Set.Icc 0 (w.len + t)
        from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      simpa [ray, position, hh] using hb
    · have hab : a ≤ b := by simp [a, b, position, hh, pos.le]
      rw [min_eq_left hab, max_eq_right hab] at hx
      simp only [a, b, position, hh, if_true] at hx
      have hb := through (x - w.tip.rod.bar.hi) (show _ ∈ Set.Icc 0 (w.len + t)
        from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      simpa [ray, position, hh, add_sub_cancel] using hb
  obtain ⟨i, hi, line, hs'⟩ := side_carrier h hist seg sub
    ⟨ray w.tip 0, spans 0 ⟨le_rfl, pos.le⟩, h.inside _ he (ray_origin _)⟩
  have same := one_direction h hi he (hs' (spans w.len ⟨w.pos.le, by linarith⟩))
    (stop_on_line hw) line.1
  exact past_rod hist hw (show w.len < w.len + t by linarith)
    (same ▸ hs' (spans _ ⟨pos.le, le_rfl⟩))

private theorem branch_of_span {W : Region} {p : Point} {v : Bool} {l r : ℝ}
    (hl : l < (if v then p.2 else p.1)) (hr : (if v then p.2 else p.1) < r)
    (sub : ∀ x ∈ Set.Ioo l r, (if v then (p.1, x) else (x, p.2)) ∈ W)
    (a : Bool) : Branch W p v a := by
  let x := if v then p.2 else p.1
  let t := min (x - l) (r - x) / 2
  have ht : 0 < t := half_pos (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr))
  refine ⟨t, ht, fun s hs => ?_⟩
  have sl' : s < x - l := by
    have hm : min (x - l) (r - x) ≤ x - l := min_le_left _ _
    dsimp [t] at hs
    linarith [hs.2, sub_pos.mpr hl]
  have sr' : s < r - x := by
    have hm : min (x - l) (r - x) ≤ r - x := min_le_right _ _
    dsimp [t] at hs
    linarith [hs.2, sub_pos.mpr hr]
  have m : offset x s a ∈ Set.Ioo l r := by
    cases a <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] <;>
      exact ⟨by linarith [hs.1], by linarith [hs.1]⟩
  cases v <;> simpa [shift, x] using sub (offset x s a) m

private theorem stop_cross (h : Diagram B D) (done : Complete B D E) (hw : w ∈ E) (a : Bool) :
    Branch (walls B D E) (stopAt w) (!w.tip.rod.bar.vertical) a := by
  let p := stopAt w
  have he : w.tip.rod ∈ D := (drawn_info done.1).2.1 (Set.mem_image_of_mem Stroke.tip hw)
  have wall : p ∈ walls B D E :=
    Or.inr (Set.mem_iUnion₂.mpr ⟨w, hw, w.len, ⟨w.pos.le, le_rfl⟩, rfl⟩)
  have nf := stop_no_forward h done.1 hw
  have hor {l r : ℝ} (hl : l < p.1) (hr : p.1 < r)
      (sub : ∀ x ∈ Set.Ioo l r, (x, p.2) ∈ walls B D E) (b : Bool) :
      Branch (walls B D E) p false b := branch_of_span (v := false) hl hr sub b
  have ver {l r : ℝ} (hl : l < p.2) (hr : p.2 < r)
      (sub : ∀ y ∈ Set.Ioo l r, (p.1, y) ∈ walls B D E) (b : Bool) :
      Branch (walls B D E) p true b := branch_of_span (v := true) hl hr sub b
  by_cases interior : p ∈ openBox B
  · rcases completed_no_ends done p interior wall with ⟨l, r, hl, hr, sub⟩ | ⟨l, r, hl, hr, sub⟩
    · cases hv : w.tip.rod.bar.vertical
      · exact (nf (by simpa only [hv] using hor hl hr sub w.tip.high)).elim
      · simpa only [Bool.not_true] using hor hl hr sub a
    · cases hv : w.tip.rod.bar.vertical
      · simpa only [Bool.not_false] using ver hl hr sub a
      · exact (nf (by simpa only [hv] using ver hl hr sub w.tip.high)).elim
  · have frame := walls_in_frame h done.1 wall
    have origin := h.inside _ he (ray_origin w.tip)
    cases hv : w.tip.rod.bar.vertical
    · have fixed : p.2 ∈ Set.Ioo B.y.lo B.y.hi := by
        simpa [p, stopAt, ray, along, hv] using origin.2
      have edge : p.1 ∉ Set.Ioo B.x.lo B.x.hi := fun hh => interior ⟨hh, fixed⟩
      have sub : ∀ y ∈ Set.Ioo B.y.lo B.y.hi, (p.1, y) ∈ walls B D E := by
        intro y hy
        exact Or.inl (Or.inl (show (p.1, y) ∈ rim B from
          ⟨⟨frame.1, ⟨hy.1.le, hy.2.le⟩⟩, fun hin => edge hin.1⟩))
      simpa only [Bool.not_false] using ver fixed.1 fixed.2 sub a
    · have fixed : p.1 ∈ Set.Ioo B.x.lo B.x.hi := by
        simpa [p, stopAt, ray, along, hv] using origin.1
      have edge : p.2 ∉ Set.Ioo B.y.lo B.y.hi := fun hh => interior ⟨fixed, hh⟩
      have sub : ∀ x ∈ Set.Ioo B.x.lo B.x.hi, (x, p.2) ∈ walls B D E := by
        intro x hx
        exact Or.inl (Or.inl (show (x, p.2) ∈ rim B from
          ⟨⟨⟨hx.1.le, hx.2.le⟩, frame.2⟩, fun hin => edge hin.2⟩))
      simpa only [Bool.not_true] using hor fixed.1 fixed.2 sub a

/-- A stroke's stopping point has exactly the two sectors on its incoming side. -/
theorem stop_sector_iff (h : Diagram B D) (done : Complete B D E) (hw : w ∈ E) (d : Dir) :
    Sector (walls B D E) (stopAt w) d ↔ ∃ a : Bool, atStop w a = d := by
  have no := stop_no_forward h done.1 hw
  have back := stop_backward (B := B) (D := D) hw
  have cross := stop_cross h done hw
  rcases d with ⟨x, y⟩
  cases hv : w.tip.rod.bar.vertical
  · constructor
    · rintro ⟨bx, _⟩
      have hx : x = !w.tip.high := by
        cases hh : w.tip.high <;> cases x <;> simp_all
      exact ⟨y, by simp [atStop, hv, hx]⟩
    · rintro ⟨a, eq⟩
      rw [← eq]
      exact ⟨by simpa [atStop, hv] using back, by simpa [atStop, hv] using cross a⟩
  · constructor
    · rintro ⟨_, by'⟩
      have hy : y = !w.tip.high := by
        cases hh : w.tip.high <;> cases y <;> simp_all
      exact ⟨x, by simp [atStop, hv, hy]⟩
    · rintro ⟨a, eq⟩
      rw [← eq]
      exact ⟨by simpa [atStop, hv] using cross a, by simpa [atStop, hv] using back⟩

end Lax610153Proofs
