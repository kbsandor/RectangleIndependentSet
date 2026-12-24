import Lax610153Proofs.SegmentBoxes
import Lax610153Proofs.SlabChain
import Lax610153Proofs.PanelContacts
import Lax610153Proofs.PartFrontier
import Lax610153Proofs.FitCuts
import Lax610153.Provisional
import Mathlib.Topology.Order.MonotoneContinuity

/-! Thin guard rectangles for a single selected level cut. -/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups
open Lax610153.Spines Lax610153.Panels
open Lax610153.Provisional Lax610153.Pieces Lax610153.Combs
open Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps Lax610153.Sectors
open Lax610153.Slices Lax610153.Arms Lax610153.Extensions
open scoped Classical

private theorem closed_level_segment (s : Segment) : IsClosed (points s) := by
  by_cases v : s.vertical
  · rw [points, if_pos v]
    exact isClosed_singleton.prod isClosed_Icc
  · rw [points, if_neg v, trace]
    exact isClosed_Icc.prod isClosed_singleton

/-- A panel's free-segment cut bound already pays for a finite
closed cover of the entire level, including its endpoint limits. -/
theorem closed_panel_cut_charge {ι : Type} {S : ι → Segment} {V : Finset ι}
    {d : ℕ} {K : Region} (cut : CutBound S V d K) :
    ∃ (G : Finset Segment) (E : Finset ι), G.card ≤ 2 ∧ E.card ≤ 12*(d+2) ∧
      (∀ p ∈ closure K, ∃ s ∈ G, p ∈ points s) ∧
      (∀ i ∈ V, i ∉ E → ∀ s ∈ G, Disjoint (points (S i)) (points s)) := by
  obtain ⟨G, count, cover, cost⟩ := cut
  let E := G.biUnion (contacts S V)
  have inc : K ⊆ ⋃ s ∈ G, points s := by
    intro p hp
    obtain ⟨s, hs, hit⟩ := cover.1 p hp
    exact Set.mem_iUnion₂.mpr ⟨s, hs, hit⟩
  have closed : IsClosed (⋃ s ∈ G, points s) :=
    isClosed_biUnion_finset fun s _ => closed_level_segment s
  refine ⟨G, E, count, Finset.card_biUnion_le.trans cost, ?_, ?_⟩
  · intro p hp
    have covered : p ∈ ⋃ s ∈ G, points s := closure_minimal inc closed hp
    obtain ⟨s, hs, hit⟩ := Set.mem_iUnion₂.mp covered
    exact ⟨s, hs, hit⟩
  · intro i hi out s hs
    apply Set.disjoint_left.mpr
    intro p hp hps
    exact out (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hi, p, hps, hp⟩⟩)

/-- A bounded number of closed level segments can be thickened to
one region without meeting a finite family of survivors. The level
segments may intersect each other. -/
theorem group_guard_of_levels {ι : Type} (S : ι → Segment) (V : Finset ι)
    (levels : Finset Segment)
    (avoid : ∀ i ∈ V, ∀ s ∈ levels, Disjoint (points (S i)) (points s)) :
    ∃ H : Region, IsRegion H ∧ sides H ≤ 8*levels.card^2 ∧
      (∀ s ∈ levels, points s ⊆ interior H) ∧
      (∀ i ∈ V, Disjoint (points (S i)) H) := by
  let O := (⋃ i ∈ V, points (S i))ᶜ
  have openO : IsOpen O :=
    (isClosed_biUnion_finset fun i _ => closed_level_segment (S i)).isOpen_compl
  have boxes (s : Segment) (hs : s ∈ levels) :
      ∃ B : Cell, proper B ∧ points s ⊆ interior (boxSet B) ∧ boxSet B ⊆ O := by
    have inside : points s ⊆ O := by
      intro p hp hit
      obtain ⟨i, hi, onSeg⟩ := Set.mem_iUnion₂.mp hit
      exact Set.disjoint_left.mp (avoid i hi s hs) onSeg hp
    obtain ⟨B, shape, _⟩ := segment_boxes_of_disjoint (S := fun _ : Unit => s)
      (V := {()}) (by
        rw [Finset.coe_singleton]
        exact Set.pairwiseDisjoint_singleton _ _) (fun _ => O)
      (fun _ _ => openO) (fun _ _ => inside)
    exact ⟨B (), shape () (Finset.mem_singleton_self ())⟩
  let : Nonempty Cell := ⟨⟨⟨0, 1⟩, ⟨0, 1⟩⟩⟩
  choose! B shape using boxes
  let C := levels.image B
  let H := area (C : Set Cell)
  have properC : ∀ D ∈ (C : Set Cell), proper D := by
    intro D hD
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hD
    exact (shape s hs).1
  have closedH : IsClosed H := by
    change IsClosed (⋃ D ∈ C, boxSet D)
    exact isClosed_biUnion_finset fun _ _ => isClosed_Icc.prod isClosed_Icc
  obtain ⟨reg, cost⟩ :=
    rectangle_difference_complexity ∅ (C : Set Cell) Set.finite_empty C.finite_toSet properC
  have eq : closure (area (C : Set Cell) \ area (∅ : Set Cell)) = H := by
    have e : area (∅ : Set Cell) = ∅ := by simp [area]
    rw [e, Set.sdiff_empty, closedH.closure_eq]
  rw [eq, Set.ncard_empty, Nat.zero_add, Set.ncard_coe_finset] at cost
  refine ⟨H, eq ▸ reg, cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Finset.card_image_le 2)),
    ?_, ?_⟩
  · intro s hs
    have sub : boxSet (B s) ⊆ H := Set.subset_iUnion₂ (s := fun D _ => boxSet D)
      (B s) (Finset.mem_image_of_mem _ hs)
    exact (shape s hs).2.1.trans (interior_mono sub)
  · intro i hi
    apply Set.disjoint_left.mpr
    intro p hp hH
    obtain ⟨D, hD, hpD⟩ := Set.mem_iUnion₂.mp hH
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hD
    exact (shape s hs).2.2 hpD (Set.mem_iUnion₂.mpr ⟨i, hi, hp⟩)

private theorem continuous_level_coord (v : Bool) : Continuous (fun p : Point => coord p v) := by
  cases v
  · exact continuous_snd
  · exact continuous_fst

/-- A limiting event of a flat panel is on the closed height segment.
This includes its width endpoints and its first and last levels. -/
theorem flat_panel_level_limit {α : Type} [TopologicalSpace α]
    (v : Bool) (l u b t : ℝ) (clock : α → ℝ) (cont : Continuous clock) :
    closure {q : Point × α | q.1 ∈ crossCut v l u b t (clock q.2)} ⊆
      {q | coord q.1 v ∈ Set.Icc l u ∧ coord q.1 (!v) = clock q.2 ∧ clock q.2 ∈ Set.Icc b t} := by
  have along := (continuous_level_coord v).comp (continuous_fst : Continuous (Prod.fst : Point × α → Point))
  have across := (continuous_level_coord (!v)).comp
    (continuous_fst : Continuous (Prod.fst : Point × α → Point))
  have stamp := cont.comp (continuous_snd : Continuous (Prod.snd : Point × α → α))
  apply closure_minimal
  · intro q h
    exact ⟨Set.Ioo_subset_Icc_self h.1, h.2.1, Set.Ioo_subset_Icc_self h.2.2⟩
  · exact (isClosed_Icc.preimage along).inter
      ((isClosed_eq across stamp).inter (isClosed_Icc.preimage stamp))

private theorem continuous_level_chart (o : Point) (a : Dir) : Continuous (chart o a) := by
  have relative (o : ℝ) (s : Bool) : Continuous (rel o s) := by
    unfold rel
    split
    · exact continuous_id.sub continuous_const
    · exact continuous_const.sub continuous_id
  exact ((relative o.1 a.1).comp continuous_fst).prodMk
    ((relative o.2 a.2).comp continuous_snd)

private theorem continuous_level_window (l u : Point) (f : ℝ ≃o ℝ) :
    Continuous (window l u f) := by
  change Continuous (fun t => (clip l.1 u.1 t, clip l.2 u.2 (f t)))
  unfold clip
  exact (continuous_const.max (continuous_id.min continuous_const)).prodMk
    (continuous_const.max (f.continuous.min continuous_const))

private theorem closed_level_band (l u : Point) : IsClosed (band l u) := by
  have side (a b : ℝ) (f : Point → ℝ) (cont : Continuous f) :
      IsClosed {p | a < b ∧ a ≤ f p} := by
    by_cases ab : a < b
    · simpa [ab] using isClosed_le continuous_const cont (f := fun _ => a)
    · simp [ab]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_snd continuous_const).inter
          ((side l.1 u.1 Prod.fst continuous_fst).union (side l.2 u.2 Prod.snd continuous_snd)))))

/-- A limiting event of a bent panel lies on one of the two closed
moving faces, including at face corners or the edge of the panel. -/
theorem bent_panel_level_limit {α : Type} [TopologicalSpace α]
    (o : Point) (a : Dir) (l u : Point) (f : ℝ ≃o ℝ) (clock : α → ℝ)
    (cont : Continuous clock) :
    closure {q : Point × α | q.1 ∈ moving o a l u f (clock q.2)} ⊆
      {q | chart o a q.1 ∈ band l u ∧
        (chart o a q.1 ∈ face (window l u f (clock q.2)) true ∨
          chart o a q.1 ∈ face (window l u f (clock q.2)) false)} := by
  have chartAt := (continuous_level_chart o a).comp
    (continuous_fst : Continuous (Prod.fst : Point × α → Point))
  have windowAt := (continuous_level_window l u f).comp
    (cont.comp (continuous_snd : Continuous (Prod.snd : Point × α → α)))
  have closedFace (v : Bool) : IsClosed {q : Point × α |
      chart o a q.1 ∈ face (window l u f (clock q.2)) v} := by
    have along := continuous_level_coord v
    have across := continuous_level_coord (!v)
    exact (isClosed_eq (along.comp chartAt) (along.comp windowAt)).inter
      ((isClosed_le continuous_const (across.comp chartAt)).inter
        (isClosed_le (across.comp chartAt) (across.comp windowAt)))
  refine closure_minimal (fun q h => ⟨interior_subset h.1, h.2⟩) ?_
  exact ((closed_level_band l u).preimage chartAt).inter ((closedFace true).union (closedFace false))

/-- When the strip clock is continuous, a limiting panel level is on
the panel frontier or on the actual cut at the limiting time. -/
theorem panel_level_limit {α : Type} [TopologicalSpace α] {m : Motion}
    (valid : m.valid) (clock : α → ℝ) (cont : Continuous clock) :
    closure {q : Point × α | q.1 ∈ m.cutAt (clock q.2)} ⊆
      {q | q.1 ∈ frontier m.region ∪ m.cutAt (clock q.2)} := by
  have panel : closure {q : Point × α | q.1 ∈ m.cutAt (clock q.2)} ⊆
      (Prod.fst : Point × α → Point) ⁻¹' m.region := by
    apply closure_minimal _ ((motion_region_closed valid).preimage continuous_fst)
    intro q h
    change q.1 ∈ m.region
    exact interior_subset ((motion_cuts valid (clock q.2)).2 h)
  intro q hit
  change q.1 ∈ frontier m.region ∨ q.1 ∈ m.cutAt (clock q.2)
  by_cases inside : q.1 ∈ interior m.region
  · apply Or.inr
    cases m with
    | flat v l u b t =>
      have bound := flat_panel_level_limit v l u b t clock cont hit
      change q.1 ∈ interior (if b < t then slab v l u b t else ∅) at inside
      split at inside
      · rw [interior_slab] at inside
        exact ⟨inside.1, bound.2.1, bound.2.1 ▸ inside.2⟩
      · simp at inside
    | bent o a l u f =>
      have bound := bent_panel_level_limit o a l u f clock cont hit
      exact ⟨(chart_interior (fun _ => Iff.rfl) q.1).mp inside, bound.2⟩
  · exact Or.inl ⟨subset_closure (panel hit), inside⟩

/-- The existing panel side and level budgets cover the limit events
of a continuous chart by at most eight closed segments. -/
theorem free_panel_level_limit_charge {α ι : Type} [TopologicalSpace α]
    {S : ι → Segment} {V : Finset ι} {m : Motion} {d : ℕ}
    (valid : m.valid) (clock : α → ℝ) (cont : Continuous clock) (r : α)
    (sidesFree : ∀ s : Segment, points s ⊆ frontier m.region → (contacts S V s).card ≤ 18*(d+2))
    (cutFree : CutBound S V d (m.cutAt (clock r))) :
    ∃ (G : Finset Segment) (E : Finset ι), G.card ≤ 8 ∧ E.card ≤ 120*(d+2) ∧
      (∀ p, (p, r) ∈ closure {q : Point × α | q.1 ∈ m.cutAt (clock q.2)} →
        ∃ s ∈ G, p ∈ points s) ∧
      (∀ i ∈ V, i ∉ E → ∀ s ∈ G, Disjoint (points (S i)) (points s)) := by
  obtain ⟨F, fCount, fSub, fCover⟩ := motion_boundary_cover valid
  obtain ⟨C, J, cCount, jCount, cCover, jClear⟩ := closed_panel_cut_charge cutFree
  let E := F.biUnion (contacts S V)
  have cardE : E.card ≤ 108*(d+2) := by
    calc
      _ ≤ ∑ s ∈ F, (contacts S V s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ F, 18*(d+2) := Finset.sum_le_sum fun s hs => sidesFree s (fSub s hs)
      _ = F.card * (18*(d+2)) := by simp
      _ ≤ 108*(d+2) := by
        simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (18*(d+2)) fCount
  refine ⟨F ∪ C, E ∪ J, (Finset.card_union_le F C).trans (by omega),
    (Finset.card_union_le E J).trans (by omega), ?_, ?_⟩
  · intro p hp
    rcases panel_level_limit valid clock cont hp with rim | cut
    · obtain ⟨s, hs, hz⟩ := fCover p rim
      exact ⟨s, Finset.mem_union_left C hs, hz⟩
    · obtain ⟨s, hs, hz⟩ := cCover p (subset_closure cut)
      exact ⟨s, Finset.mem_union_right F hs, hz⟩
  · intro i hi safe s hs
    rcases Finset.mem_union.mp hs with rim | cut
    · exact Set.disjoint_left.mpr fun p hp hz => safe (Finset.mem_union_left J
        (Finset.mem_biUnion.mpr ⟨s, rim, Finset.mem_filter.mpr ⟨hi, p, hz, hp⟩⟩))
    · exact jClear i hi (fun bad => safe (Finset.mem_union_right E bad)) s cut

/-- In the interior of its supporting panel, a fitted arm meets a
limiting level only at the arm's event time. -/
theorem panel_level_limit_arm_time {α : Type} [TopologicalSpace α]
    {m : Motion} {w : Stroke} {x : ℝ} (valid : m.valid) (fit : m.fits w x)
    (clock : α → ℝ) (cont : Continuous clock) {p : Point} {r : α}
    (inside : p ∈ interior m.region) (onArm : p ∈ arm w.tip x)
    (hit : (p, r) ∈ closure {q : Point × α | q.1 ∈ m.cutAt (clock q.2)}) :
    clock r = m.time w := by
  have cut : p ∈ m.cutAt (clock r) :=
    (panel_level_limit valid clock cont hit).resolve_left fun rim => rim.2 inside
  by_contra other
  have meets : p ∈ arm w.tip x ∩ m.cutAt (clock r) := ⟨onArm, cut⟩
  rw [fit_cut valid fit, if_neg other] at meets
  exact meets.elim

end Lax610153Proofs
