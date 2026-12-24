import Lax610153.Banks
import Lax610153Proofs.Classification

/-!
# A spine passing into a group contributes a tile label
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks

private theorem avoid_coordinates {s : Segment} {p : Point} {U : Region} {X : Set ℝ}
    (ho : IsOpen U) (hp : p ∈ points s) (pu : p ∈ U) (fin : X.Finite) :
    ∃ a ∈ Set.Ioo s.lo s.hi \ X, along s a ∈ U := by
  obtain ⟨a, ha, rfl⟩ := on_rod hp
  have denseCompl : Dense (Xᶜ) := by
    simpa [Set.sdiff_eq] using dense_univ.sdiff_finite fin
  have close : a ∈ closure (Set.Ioo s.lo s.hi \ X) := by
    apply closure_minimal (denseCompl.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    rwa [closure_Ioo s.length_pos.ne]
  have cont : Continuous (along s) := by
    change Continuous (fun x : ℝ => along s x)
    cases dir : s.vertical
    · simp only [along, dir, Bool.false_eq_true, if_false]
      exact continuous_id.prodMk continuous_const
    · simp only [along, dir, if_true]
      exact continuous_const.prodMk continuous_id
  obtain ⟨b, bu, hb⟩ := mem_closure_iff.mp close _ (ho.preimage cont) pu
  exact ⟨b, hb, bu⟩

private theorem rod_side_label {B : Cell} {D : Set Rod} {E : Set Stroke} {i : Rod}
    {s : Segment} {q : Point} {a : Option ℕ} (h : Diagram B D) (hi : i ∈ D)
    (lab : carries B D E s a) (hs : q ∈ points s) (hq : q ∈ points i.bar)
    (dir : s.vertical = i.bar.vertical) : some i.label = a := by
  cases a with
  | none => exact ((lab hs).2 (h.inside i hi hq)).elim
  | some n =>
    obtain ⟨_, j, hj, name, parallel, cover⟩ := lab
    have eq := one_direction h hj hi (cover hs) (Or.inl hq) (parallel.1.trans dir)
    exact congrArg some (eq ▸ name)

private theorem endpoints_or_interior {l r x : ℝ} (hx : x ∈ Set.Icc l r)
    (hn : x ∉ Set.Ioo l r) : x = l ∨ x = r := by
  rcases hx.1.eq_or_lt with eq | hl
  · exact Or.inl eq.symm
  rcases hx.2.eq_or_lt with eq | hr
  · exact Or.inr eq
  exact (hn ⟨hl, hr⟩).elim

theorem spine_present {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {C : Set Cell} {i : Rod} {p : Point}
    (c : Plan B D M E F L) (sub : C ⊆ (F : Set Cell)) (hi : i ∈ M)
    (hp : p ∈ points i.bar) (ha : p ∈ interior (area C)) :
    ∃ R ∈ C, some i.label ∈ labelsOf (L R) := by
  let X : Set ℝ := ⋃ R ∈ (F : Set Cell), ({R.x.lo, R.x.hi, R.y.lo, R.y.hi} : Set ℝ)
  have fin : X.Finite := F.finite_toSet.biUnion fun _ _ => by simp
  obtain ⟨a, aa, aq⟩ := avoid_coordinates isOpen_interior hp ha fin
  obtain ⟨R, hR, hbox⟩ := Set.mem_iUnion₂.mp (interior_subset aq)
  have fromF := sub hR
  have t := (c.tiles R).mp fromF
  obtain ⟨south, east, north, west⟩ := c.labels R t
  have hiD := c.spines.sub hi
  have hrod : along i.bar a ∈ points i.bar := along_mem.mpr ⟨aa.1.1.le, aa.1.2.le⟩
  have notOpen : along i.bar a ∉ openBox R := by
    intro inside
    exact Set.disjoint_left.mp t.empty inside (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hiD, hrod⟩)))
  have avoid : a ∉ ({R.x.lo, R.x.hi, R.y.lo, R.y.hi} : Set ℝ) := fun hit =>
    aa.2 (Set.mem_iUnion₂.mpr ⟨R, fromF, hit⟩)
  have interiorAlong {l r : ℝ} (closed : a ∈ Set.Icc l r)
      (hl : l ∈ ({R.x.lo, R.x.hi, R.y.lo, R.y.hi} : Set ℝ))
      (hr : r ∈ ({R.x.lo, R.x.hi, R.y.lo, R.y.hi} : Set ℝ)) : a ∈ Set.Ioo l r :=
    ⟨lt_of_le_of_ne closed.1 (fun eq => avoid (eq ▸ hl)),
      lt_of_le_of_ne closed.2 (fun eq => avoid (eq.symm ▸ hr))⟩
  refine ⟨R, hR, ?_⟩
  cases dir : i.bar.vertical
  · simp only [along, dir, Bool.false_eq_true, if_false] at hbox hrod notOpen
    have openX : a ∈ Set.Ioo R.x.lo R.x.hi := interiorAlong hbox.1 (by simp) (by simp)
    rcases endpoints_or_interior hbox.2 (fun h => notOpen ⟨openX, h⟩) with lower | upper
    · exact ⟨(true, true), Or.inl (rod_side_label c.diagram hiD south ⟨hbox.1, lower⟩ hrod dir.symm)⟩
    · exact ⟨(true, false), Or.inl (rod_side_label c.diagram hiD north ⟨hbox.1, upper⟩ hrod dir.symm)⟩
  · simp only [along, dir, if_true] at hbox hrod notOpen
    have openY : a ∈ Set.Ioo R.y.lo R.y.hi := interiorAlong hbox.2 (by simp) (by simp)
    rcases endpoints_or_interior hbox.1 (fun h => notOpen ⟨h, openY⟩) with left | right
    · exact ⟨(true, true), Or.inr (rod_side_label c.diagram hiD west ⟨left, hbox.2⟩ hrod dir.symm)⟩
    · exact ⟨(false, true), Or.inr (rod_side_label c.diagram hiD east ⟨right, hbox.2⟩ hrod dir.symm)⟩

end Lax610153Proofs
