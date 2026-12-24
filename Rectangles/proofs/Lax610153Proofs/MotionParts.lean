import Lax610153.Slices
import Lax610153Proofs.OpenBand
import Lax610153Proofs.PairingTheorem

/-!
# Validity, joining, and separation of time slices
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Patterns Lax610153.Sectors Lax610153.Shapes
open Lax610153.Sweeps Lax610153.Slices

private theorem clip_bounds {l r : ℝ} (h : l ≤ r) (t : ℝ) : l ≤ clip l r t ∧ clip l r t ≤ r :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

private theorem flat_region_subset (v : Bool) (l r b t : ℝ) :
    (Motion.flat v l r b t).region ⊆ slab v l r b t := by
  simp only [Motion.region]
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

private theorem flat_join (v : Bool) (l r : ℝ) {b c t : ℝ} (bc : b ≤ c) (ct : c ≤ t) :
    (Motion.flat v l r b c).region ∪ (Motion.flat v l r c t).region =
      (Motion.flat v l r b t).region := by
  rcases bc.eq_or_lt with eq | hbc
  · subst c
    simp [Motion.region]
  rcases ct.eq_or_lt with eq | hct
  · subst t
    simp [Motion.region]
  simp only [Motion.region, if_pos hbc, if_pos hct, if_pos (hbc.trans hct)]
  ext p
  constructor
  · rintro (⟨cross, along⟩ | ⟨cross, along⟩)
    · exact ⟨cross, along.1, along.2.trans ct⟩
    · exact ⟨cross, bc.trans along.1, along.2⟩
  · rintro ⟨cross, along⟩
    by_cases before : coord p (!v) ≤ c
    · exact Or.inl ⟨cross, along.1, before⟩
    · exact Or.inr ⟨cross, le_of_not_ge before, along.2⟩

private theorem interior_prechart {o : Point} {a : Dir} {R : Region} {p : Point} :
    p ∈ interior (chart o a ⁻¹' R) ↔ chart o a p ∈ interior R :=
  chart_interior (fun _ => Iff.rfl) p

theorem part_valid {m : Motion} (h : m.valid) {s t : ℝ} (st : s ≤ t) :
    (m.part s t).valid ∧ (m.part s t).region ⊆ m.region := by
  cases m with
  | flat v l r b e =>
    obtain ⟨lr, be⟩ := h
    refine ⟨⟨lr, clamp_increasing be st⟩, ?_⟩
    by_cases moving : clip b e s < clip b e t
    · have starts := (clip_bounds be s).1
      have stops := (clip_bounds be t).2
      have active := starts.trans_lt (moving.trans_le stops)
      simp only [Motion.part, Motion.region, if_pos moving, if_pos active]
      rintro p ⟨cross, along⟩
      exact ⟨cross, starts.trans along.1, along.2.trans stops⟩
    · simp only [Motion.part, Motion.region, if_neg moving]
      exact Set.empty_subset _
  | bent o a l r f =>
    obtain ⟨lr, xp, yp, form⟩ := h
    obtain ⟨mono, bounds, _⟩ := window_properties lr f
    have start := (bounds s).1
    refine ⟨⟨mono st, xp.trans_le start.1, yp.trans_le start.2, form⟩, ?_⟩
    have sub : band (window l r f s) (window l r f t) ⊆ band l r := by
      rw [← swept_interval lr f st]
      exact fun _ hz => Or.inl (Or.inr hz)
    exact Set.preimage_mono sub

theorem part_join {m : Motion} (h : m.valid) {s t u : ℝ} (st : s ≤ t) (tu : t ≤ u) :
    (m.part s t).region ∪ (m.part t u).region = (m.part s u).region := by
  cases m with
  | flat v l r b e =>
    obtain ⟨_, be⟩ := h
    exact flat_join v l r (clamp_increasing be st) (clamp_increasing be tu)
  | bent o a l r f =>
    obtain ⟨lr, _, _, _⟩ := h
    have mono := (window_properties lr f).1
    simp only [Motion.part, Motion.region, ← Set.preimage_union, band_union (mono st) (mono tu)]

theorem part_apart {m : Motion} (h : m.valid) {s t u z : ℝ} (st : s ≤ t) (tu : t ≤ u)
    (uz : u ≤ z) : Disjoint (interior (m.part s t).region) (interior (m.part u z).region) := by
  apply Set.disjoint_left.mpr
  intro p first second
  cases m with
  | flat v l r b e =>
    obtain ⟨_, be⟩ := h
    have a := interior_mono (flat_region_subset v l r (clip b e s) (clip b e t)) first
    have b := interior_mono (flat_region_subset v l r (clip b e u) (clip b e z)) second
    rw [interior_slab] at a b
    exact a.2.2.not_ge ((clamp_increasing be tu).trans b.2.1.le)
  | bent o a l r f =>
    obtain ⟨lr, xl, yl, _⟩ := h
    obtain ⟨mono, bounds, _⟩ := window_properties lr f
    have start := (bounds s).1
    have sep := band_apart (mono st) (mono uz) ⟨xl.le.trans start.1, yl.le.trans start.2⟩ (mono tu)
    exact Set.disjoint_left.mp sep (interior_prechart.mp first) (interior_subset (interior_prechart.mp second))

end Lax610153Proofs
