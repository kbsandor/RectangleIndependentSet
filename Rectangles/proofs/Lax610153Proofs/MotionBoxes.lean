import Lax610153.Slices
import Lax610153Proofs.BandBoxes
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Extensions
open Lax610153.Regions Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Panels Lax610153.Arms Lax610153.Shapes Lax610153.Sweeps
open Lax610153.Schedules Lax610153.Slices

private def slabBox (v : Bool) (l r b t : ℝ) : Cell :=
  if v then ⟨⟨l, r⟩, ⟨b, t⟩⟩ else ⟨⟨b, t⟩, ⟨l, r⟩⟩

private theorem slab_box_proper {l r b t : ℝ} (v : Bool) (lr : l < r) (bt : b < t) :
    proper (slabBox v l r b t) := by
  cases v
  · exact ⟨bt, lr⟩
  · exact ⟨lr, bt⟩

private theorem slab_box_eq (v : Bool) (l r b t : ℝ) :
    boxSet (slabBox v l r b t) = slab v l r b t := by
  ext p
  cases v
  · exact and_comm
  · rfl

private theorem slab_interior_iff (v : Bool) (l r b t : ℝ) (p : Point) :
    p ∈ interior (slab v l r b t) ↔ coord p v ∈ Set.Ioo l r ∧ coord p (!v) ∈ Set.Ioo b t := by
  rw [← slab_box_eq]
  cases v
  · change p ∈ interior (Set.Icc b t ×ˢ Set.Icc l r) ↔ _
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact and_comm
  · change p ∈ interior (Set.Icc l r ×ˢ Set.Icc b t) ↔ _
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    rfl

/-- Each motion region has at most two proper rectangular pieces. -/
theorem motion_boxes {m : Motion} (h : m.valid) :
    ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2 ∧ (∀ Q ∈ F, proper Q) ∧
      F.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧ area F = m.region := by
  cases m with
  | flat v l r b t =>
    have lr : l < r := h.1
    by_cases bt : b < t
    · let Q := slabBox v l r b t
      refine ⟨{Q}, Set.finite_singleton _, by simp, ?_, ?_, ?_⟩
      · intro R hR
        have eq : R = Q := Set.mem_singleton_iff.mp hR
        exact eq.symm ▸ slab_box_proper v lr bt
      · intro R hR S hS ne
        have eqR : R = Q := Set.mem_singleton_iff.mp hR
        have eqS : S = Q := Set.mem_singleton_iff.mp hS
        exact (ne (eqR.trans eqS.symm)).elim
      · simp [area, Motion.region, bt, Q, slab_box_eq]
    · exact ⟨∅, Set.finite_empty, by simp, by simp, by simp, by simp [area, Motion.region, bt]⟩
  | bent o a l r f =>
    exact band_boxes h.1 ⟨h.2.1, h.2.2.1⟩

/-- The arms of either orientation fit inside one proper rectangle in the motion region. -/
theorem motion_corridor {m : Motion} {v : Bool} (h : m.valid)
    (any : ∃ w x, m.fits w x ∧ sideOf w = v) :
    ∃ R : Cell, proper R ∧ boxSet R ⊆ m.region ∧
      ∀ w x, m.fits w x → sideOf w = v → arm w.tip x ⊆ interior (boxSet R) := by
  cases m with
  | flat a l r b t =>
    obtain ⟨_, _, fit, _⟩ := any
    have bt : b < t := fit.2.1
    refine ⟨slabBox a l r b t, slab_box_proper a h.1 bt, ?_, ?_⟩
    · rw [Motion.region, if_pos bt, slab_box_eq]
    · intro w x held _
      rw [slab_box_eq]
      exact held.2.2
  | bent o a l r f =>
    obtain ⟨w, x, fit, orientation⟩ := any
    have xbase : baseCoord o a w ∈ Set.Ioo (coord l (sideOf w)) (coord r (sideOf w)) := fit.2.2.1
    rw [orientation] at xbase
    have grows := xbase.1.trans xbase.2
    obtain ⟨R, size, sub, shape⟩ := band_corridor h.1 ⟨h.2.1, h.2.2.1⟩ grows
    refine ⟨R, size, sub, ?_⟩
    intro w x held side p hp
    obtain ⟨_, _, base, _, height, image, _⟩ := held
    have onStick : chart o a p ∈ stick (sideOf w) (baseCoord o a w) (tipHeight o a w) :=
      image ▸ Set.mem_image_of_mem _ hp
    rw [side] at onStick base height
    obtain ⟨s, hs, eq⟩ := onStick
    have alongCut : coord (chart o a p) v ∈ Set.Ioo (coord l v) (coord r v) ∧
        coord (chart o a p) (!v) ∈ Set.Ioo 0 (coord r (!v)) := by
      rw [← eq]
      cases v <;> exact ⟨base, hs.1, hs.2.trans_lt height⟩
    have chartSlab (z : Point) : z ∈ boxSet R ↔
        chart o a z ∈ slab v (coord l v) (coord r v) 0 (coord r (!v)) :=
      shape z
    exact (chart_interior chartSlab p).mpr ((slab_interior_iff _ _ _ _ _ _).mpr alongCut)

end Lax610153Proofs
