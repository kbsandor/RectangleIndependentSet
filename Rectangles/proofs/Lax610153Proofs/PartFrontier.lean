import Lax610153Proofs.SweptBands

/-!
# Boundaries of motion slices and finite sweeps
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Patterns
open Lax610153.Shapes Lax610153.Sweeps Lax610153.Pieces Lax610153.Slices
open Lax610153.Groups Lax610153.Panels Lax610153.TimeRanges Lax610153.Bands
open Lax610153.Predecessor Lax610153.BandRegions
open Lax610153.Versions (Record)
open scoped Classical

/-- A valid motion region is closed, including idle slices. -/
theorem motion_region_closed {m : Motion} (h : m.valid) : IsClosed m.region := by
  obtain ⟨F, finite, _, _, _, eq⟩ := motion_boxes h
  rw [← eq]
  exact finite.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc

private theorem frontier_of_closed {R : Region} (closed : IsClosed R) :
    frontier R = R \ interior R := by
  rw [frontier, closed.closure_eq]

private theorem band_face_right {q z : Point} (hx : z.1 = q.1)
    (hy : 0 ≤ z.2 ∧ z.2 ≤ q.2) : z ∈ face q true :=
  ⟨hx, hy⟩

private theorem band_face_top {q z : Point} (hy : z.2 = q.2)
    (hx : 0 ≤ z.1 ∧ z.1 ≤ q.1) : z ∈ face q false :=
  ⟨hy, hx⟩

private theorem band_slice_cut {l r a b z : Point} (ab : a ≤ b)
    (apos : 0 ≤ a.1 ∧ 0 ≤ a.2) (inBand : z ∈ interior (band l r))
    (inPart : z ∈ band a b) (outPart : z ∉ interior (band a b)) :
    z ∈ cut l r a ∪ cut l r b := by
  obtain ⟨zx, zy, xb, yb, grow⟩ := inPart
  obtain ⟨xpos, ypos, _, _⟩ := band_inside inBand
  rcases xb.eq_or_lt with xeq | xlt
  · exact Or.inr ⟨inBand, Or.inl (band_face_right xeq ⟨zy, yb⟩)⟩
  rcases yb.eq_or_lt with yeq | ylt
  · exact Or.inr ⟨inBand, Or.inr (band_face_top yeq ⟨zx, xlt.le⟩)⟩
  have low : ¬ (a.1 < z.1 ∨ a.2 < z.2) :=
    fun h => outPart ((open_band ab apos).mpr ⟨xpos, ypos, xlt, ylt, h⟩)
  have xa : z.1 ≤ a.1 := le_of_not_gt fun h => low (Or.inl h)
  have ya : z.2 ≤ a.2 := le_of_not_gt fun h => low (Or.inr h)
  rcases grow with ⟨_, ax⟩ | ⟨_, ay⟩
  · exact Or.inl ⟨inBand, Or.inl (band_face_right (xa.antisymm ax) ⟨zy, ya⟩)⟩
  · exact Or.inl ⟨inBand, Or.inr (band_face_top (ya.antisymm ay) ⟨zx, xa⟩)⟩

/-- A slice only adds its endpoint cuts to the available panels' frontier. -/
theorem part_frontier {m : Motion} (h : m.valid) {l u : ℝ} (le : l ≤ u) :
    frontier (m.part l u).region ⊆ frontier m.region ∪ (m.cutAt l ∪ m.cutAt u) := by
  obtain ⟨valid, sub⟩ := part_valid h le
  intro p hp
  rw [frontier_of_closed (motion_region_closed valid)] at hp
  have old : p ∈ m.region := sub hp.1
  by_cases inside : p ∈ interior m.region
  · right
    cases m with
    | flat v a b s t =>
      let c := clip s t l
      let d := clip s t u
      have active : c < d := by
        by_contra hh
        have em : ((Motion.flat v a b s t).part l u).region = ∅ := by
          change (if c < d then slab v a b c d else ∅) = ∅
          rw [if_neg hh]
        exact Set.notMem_empty p (em ▸ hp.1)
      have original : s < t := by
        by_contra hh
        have em : (Motion.flat v a b s t).region = ∅ := by simp [Motion.region, hh]
        exact Set.notMem_empty p (em ▸ old)
      have hp' : p ∈ slab v a b c d ∧ p ∉ interior (slab v a b c d) := by
        change p ∈ (if c < d then slab v a b c d else ∅) \
          interior (if c < d then slab v a b c d else ∅) at hp
        rw [if_pos active] at hp
        exact hp
      have mid : coord p v ∈ Set.Ioo a b ∧ coord p (!v) ∈ Set.Ioo s t := by
        rw [Motion.region, if_pos original, interior_slab] at inside
        exact inside
      have border : coord p (!v) = c ∨ coord p (!v) = d := by
        rcases (hp'.1.2.1).eq_or_lt with eq | lt
        · exact Or.inl eq.symm
        rcases (hp'.1.2.2).eq_or_lt with eq | gt
        · exact Or.inr eq
        exfalso
        apply hp'.2
        rw [interior_slab]
        exact ⟨mid.1, lt, gt⟩
      rcases border with left | right
      · have eq : coord p (!v) = l := by
          apply Eq.symm
          apply ((clamp_cross mid.2).2.2).mp
          exact left.symm
        exact Or.inl ⟨mid.1, eq, eq ▸ mid.2⟩
      · have eq : coord p (!v) = u := by
          apply Eq.symm
          apply ((clamp_cross mid.2).2.2).mp
          exact right.symm
        exact Or.inr ⟨mid.1, eq, eq ▸ mid.2⟩
    | bent o d a b f =>
      have convert {R : Region} :
          p ∈ interior (chart o d ⁻¹' R) ↔ chart o d p ∈ interior R :=
        chart_interior (fun _ => Iff.rfl) p
      obtain ⟨ordered, xpos, ypos, _⟩ := h
      obtain ⟨mono, bounds, _⟩ := window_properties ordered f
      have start := (bounds l).1
      exact band_slice_cut (mono le) ⟨xpos.le.trans start.1, ypos.le.trans start.2⟩
        (convert.mp inside) hp.1 (fun hin => hp.2 (convert.mpr hin))
  · left
    rw [frontier_of_closed (motion_region_closed h)]
    exact ⟨old, inside⟩

/-- Every point on a finite sweep frontier lies on a host frontier
or on an endpoint cut of a row in its finite representation. -/
theorem sweep_frontier {B : Cell} {A : Source B} {m s : ℕ} {f : Tick → Prop}
    (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    {W : Set (Set Tick)} (fin : W.Finite) (bands : ∀ I ∈ W, Band I)
    (exactly : ∀ a, f a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1) :
    frontier (sweep A f) ⊆ ⋃ I ∈ W,
      (frontier (area (panel I)) ∪
        ((A.m (panel I)).cutAt (lower I) ∪ (A.m (panel I)).cutAt (upper I))) := by
  obtain ⟨valid, eq⟩ := sweep_eq r state fin bands exactly
  have closed (I : Set Tick) (hi : I ∈ W) :
      IsClosed (((A.m (panel I)).part (lower I) (upper I)).region) :=
    motion_region_closed ((part_valid (A.valid _ (valid I hi).1) (valid I hi).2).1)
  intro p hp
  rw [eq, frontier_of_closed (fin.isClosed_biUnion closed)] at hp
  obtain ⟨I, hi, pin⟩ := Set.mem_iUnion₂.mp hp.1
  have front : p ∈ frontier (((A.m (panel I)).part (lower I) (upper I)).region) := by
    rw [frontier_of_closed (closed I hi)]
    exact ⟨pin, fun h => hp.2 (interior_mono
      (fun _ h' => Set.mem_iUnion₂.mpr ⟨I, hi, h'⟩) h)⟩
  have cut := part_frontier (A.valid _ (valid I hi).1) (valid I hi).2 front
  rw [A.region _ (valid I hi).1] at cut
  exact Set.mem_iUnion₂.mpr ⟨I, hi, cut⟩

end Lax610153Proofs
