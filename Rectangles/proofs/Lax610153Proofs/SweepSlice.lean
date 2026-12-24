import Lax610153.Sweeps
import Lax610153Proofs.BandGeometry
import Lax610153Proofs.Clamp

namespace Lax610153Proofs
open Lax610153.Sweeps Lax610153.Shapes Lax610153.Definitions

/-- The clamped window is increasing and covers both extreme contacts. -/
theorem window_properties {l r : Point} (le : l ≤ r) (f : ℝ ≃o ℝ) :
    Monotone (window l r f) ∧ (∀ t, l ≤ window l r f t ∧ window l r f t ≤ r) ∧
      (∃ a b : ℝ, a ≤ b ∧ window l r f a = l ∧ window l r f b = r) := by
  change l.1 ≤ r.1 ∧ l.2 ≤ r.2 at le
  refine ⟨?_, ?_, ?_⟩
  · intro s t st
    exact ⟨clamp_increasing le.1 st, clamp_increasing le.2 (f.monotone st)⟩
  · intro t
    exact ⟨⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨max_le le.1 (min_le_right _ _), max_le le.2 (min_le_right _ _)⟩⟩
  · let a := min l.1 (f.symm l.2)
    let b := max r.1 (f.symm r.2)
    have ax : a ≤ l.1 := min_le_left _ _
    have ay : f a ≤ l.2 := by
      simpa only [f.apply_symm_apply] using f.monotone (min_le_right l.1 (f.symm l.2))
    have bx : r.1 ≤ b := le_max_left _ _
    have byCoord : r.2 ≤ f b := by
      simpa only [f.apply_symm_apply] using f.monotone (le_max_right r.1 (f.symm r.2))
    refine ⟨a, b, ax.trans (le.1.trans bx), Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · exact max_eq_left ((min_le_left a r.1).trans ax)
    · exact max_eq_left ((min_le_left (f a) r.2).trans ay)
    · change max l.1 (min b r.1) = r.1
      rw [min_eq_right bx, max_eq_right le.1]
    · change max l.2 (min (f b) r.2) = r.2
      rw [min_eq_right byCoord, max_eq_right le.2]

/-- The bands before, during, and after a window interval cover the full band. -/
theorem swept_interval {l r : Point} (le : l ≤ r) (f : ℝ ≃o ℝ) {s t : ℝ}
    (st : s ≤ t) :
    band l (window l r f s) ∪ band (window l r f s) (window l r f t) ∪
      band (window l r f t) r = band l r := by
  obtain ⟨mono, bounds, _⟩ := window_properties le f
  rw [band_union (bounds s).1 (mono st), band_union (bounds t).1 (bounds t).2]

private theorem closure_interior_box {a b c d : ℝ} (ab : a < b) (cd : c < d) :
    closure (interior (Set.Icc a b ×ˢ Set.Icc c d)) = Set.Icc a b ×ˢ Set.Icc c d := by
  rw [interior_prod_eq, closure_prod_eq, closure_interior_Icc ab.ne, closure_interior_Icc cd.ne]

/-- A prefix with a positive upper corner is the regularized intersection
of the full band with the anchored box at that corner. -/
theorem prefix_box {l r q : Point} (hl : l ≤ q) (hr : q ≤ r) (pos : 0 ≤ l.1 ∧ 0 ≤ l.2)
    (outer : 0 < q.1 ∧ 0 < q.2) :
    band l q = closure (interior (band l r ∩ anchored q)) := by
  have inFull : band l q ⊆ band l r := by
    rw [← band_union hl hr]
    exact Set.subset_union_left
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ ?_)
  · intro z hz
    obtain ⟨x0, y0, xq, yq, growth⟩ := hz
    rcases growth with ⟨width, px⟩ | ⟨height, py⟩
    · have inside : Set.Icc l.1 q.1 ×ˢ Set.Icc 0 q.2 ⊆ band l r ∩ anchored q := by
        rintro w ⟨⟨lx, rx⟩, ⟨ly, ry⟩⟩
        have x0' := pos.1.trans lx
        exact ⟨inFull ⟨x0', ly, rx, ry, Or.inl ⟨width, lx⟩⟩, ⟨⟨x0', rx⟩, ⟨ly, ry⟩⟩⟩
      have mem : z ∈ closure (interior (Set.Icc l.1 q.1 ×ˢ Set.Icc 0 q.2)) := by
        rw [closure_interior_box width outer.2]
        exact ⟨⟨px, xq⟩, ⟨y0, yq⟩⟩
      exact closure_mono (interior_mono inside) mem
    · have inside : Set.Icc 0 q.1 ×ˢ Set.Icc l.2 q.2 ⊆ band l r ∩ anchored q := by
        rintro w ⟨⟨lx, rx⟩, ⟨ly, ry⟩⟩
        have y0' := pos.2.trans ly
        exact ⟨inFull ⟨lx, y0', rx, ry, Or.inr ⟨height, ly⟩⟩, ⟨⟨lx, rx⟩, ⟨y0', ry⟩⟩⟩
      have mem : z ∈ closure (interior (Set.Icc 0 q.1 ×ˢ Set.Icc l.2 q.2)) := by
        rw [closure_interior_box outer.1 height]
        exact ⟨⟨x0, xq⟩, ⟨py, yq⟩⟩
      exact closure_mono (interior_mono inside) mem
  · intro z hz
    have qInterior := interior_mono (Set.inter_subset_right (s := band l r) (t := anchored q)) hz
    rw [anchored, interior_prod_eq, interior_Icc, interior_Icc] at qInterior
    have hband : z ∈ band l r := (interior_subset hz).1
    refine ⟨qInterior.1.1.le, qInterior.2.1.le, qInterior.1.2.le, qInterior.2.2.le, ?_⟩
    rcases hband.2.2.2.2 with ⟨_, hx⟩ | ⟨_, hy⟩
    · exact Or.inl ⟨hx.trans_lt qInterior.1.2, hx⟩
    · exact Or.inr ⟨hy.trans_lt qInterior.2.2, hy⟩
  · rw [band_regular pos hl outer]
    exact isClosed_closure

end Lax610153Proofs
