import Lax610153.Subdivision
import Lax610153Proofs.OpenBand
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Shapes Lax610153.Patterns
open Lax610153.Sectors Lax610153.Groups Lax610153.Slices

private theorem coord_mono (v : Bool) : Monotone (fun p : Point => coord p v) := by
  cases v
  · exact fun _ _ h => h.2
  · exact fun _ _ h => h.1

private theorem slab_connected_in_order (v : Bool) (l r b t : ℝ) :
    (interior (slab v l r b t)).OrdConnected := by
  rw [interior_slab]
  refine ⟨?_⟩
  rintro p ⟨p₁, p₂⟩ q ⟨q₁, q₂⟩ z hz
  exact ⟨Set.ordConnected_Ioo.out p₁ q₁ ⟨coord_mono v hz.1, coord_mono v hz.2⟩,
    Set.ordConnected_Ioo.out p₂ q₂ ⟨coord_mono (!v) hz.1, coord_mono (!v) hz.2⟩⟩

private theorem band_connected_in_order {l r : Point} (le : l ≤ r) (p : 0 ≤ l.1 ∧ 0 ≤ l.2) :
    (interior (band l r)).OrdConnected := by
  refine ⟨?_⟩
  intro x hx y hy z hz
  obtain ⟨xpos, ypos, _, _, beyond⟩ := (open_band le p).mp hx
  obtain ⟨_, _, xbound, ybound, _⟩ := (open_band le p).mp hy
  exact (open_band le p).mpr
    ⟨xpos.trans_le hz.1.1, ypos.trans_le hz.1.2,
      hz.2.1.trans_lt xbound, hz.2.2.trans_lt ybound,
      beyond.imp (fun h => h.trans_le hz.1.1) (fun h => h.trans_le hz.1.2)⟩

private theorem along_mono (s : Segment) : Monotone (along s) := by
  intro x y h
  cases hv : s.vertical
  · exact ⟨by simpa [along, hv] using h, by simp [along, hv]⟩
  · exact ⟨by simp [along, hv], by simpa [along, hv] using h⟩

private theorem chart_line_order (o : Point) (a : Dir) (s : Segment) :
    Monotone (fun x => chart o a (along s x)) ∨ Antitone (fun x => chart o a (along s x)) := by
  cases hv : s.vertical
  · cases ha : a.1
    · right
      intro x y h
      exact ⟨by simpa [chart, along, rel, hv, ha] using sub_le_sub_left h o.1,
        by simp [chart, along, hv]⟩
    · left
      intro x y h
      exact ⟨by simpa [chart, along, rel, hv, ha] using sub_le_sub_right h o.1,
        by simp [chart, along, hv]⟩
  · cases ha : a.2
    · right
      intro x y h
      exact ⟨by simp [chart, along, hv],
        by simpa [chart, along, rel, hv, ha] using sub_le_sub_left h o.2⟩
    · left
      intro x y h
      exact ⟨by simp [chart, along, hv],
        by simpa [chart, along, rel, hv, ha] using sub_le_sub_right h o.2⟩

/-- The intersection of an axis-parallel line with the open motion region
is an interval in the line coordinate. -/
theorem line_interval {m : Motion} (h : m.valid) (s : Segment) :
    {x : ℝ | along s x ∈ interior m.region}.OrdConnected := by
  change ((along s) ⁻¹' interior m.region).OrdConnected
  cases m with
  | flat v l r b t =>
    by_cases bt : b < t
    · simpa only [Motion.region, if_pos bt] using
        (slab_connected_in_order v l r b t).preimage_mono (along_mono s)
    · simp only [Motion.region, if_neg bt, interior_empty, Set.preimage_empty, Set.ordConnected_empty]
  | bent o a l r f =>
    have eq : (along s) ⁻¹' interior (Motion.bent o a l r f).region =
        (fun x => chart o a (along s x)) ⁻¹' interior (band l r) := by
      ext x
      exact chart_interior (S := (Motion.bent o a l r f).region) (T := band l r)
        (o := o) (a := a) (fun _ => Iff.rfl) (along s x)
    rw [eq]
    have bandOrder := band_connected_in_order h.1 ⟨h.2.1.le, h.2.2.1.le⟩
    exact (chart_line_order o a s).elim bandOrder.preimage_mono bandOrder.preimage_anti

end Lax610153Proofs
