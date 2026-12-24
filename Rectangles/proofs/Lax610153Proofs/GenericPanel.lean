import Lax610153Proofs.MotionEvent
import Lax610153Proofs.PanelContacts
import Lax610153Proofs.PartFrontier
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups
open Lax610153.Panels Lax610153.Spines Lax610153.Slices
open Lax610153.Predecessor Lax610153.TimeRanges Lax610153.Bands
open Lax610153.Versions (Record)

private theorem point_on_line {p : Point} {s : Segment} (h : p ∈ points s) :
    p.1 = s.level ∨ p.2 = s.level := by
  by_cases v : s.vertical
  · rw [points, if_pos v] at h
    exact Or.inl (Set.mem_singleton_iff.mp h.1)
  · rw [points, if_neg v, trace] at h
    exact Or.inr (Set.mem_singleton_iff.mp h.2)

private theorem generic_motion {m : Motion} (valid : m.valid)
    (E : Set ℝ) (count : E.Countable) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ m.region, p.1 ∉ Z → p.2 ∉ Z →
      ∃ t ∉ E, p ∈ m.cutAt t ∧ ∀ l u, l < t → t < u →
        p ∈ interior (m.part l u).region ∧ p ∈ frontier (m.part l t).region ∧
          p ∈ frontier (m.part t u).region := by
  classical
  obtain ⟨G, _, _, cover⟩ := motion_boundary_cover valid
  obtain ⟨X, Y, event⟩ := motion_point_event valid
  obtain ⟨W, hW, avoid⟩ := motion_countable_avoid valid count
  let lines : Set ℝ := ↑(G.image Segment.level)
  let Z := lines ∪ (↑X : Set ℝ) ∪ (↑Y : Set ℝ) ∪ W
  have size : Z.Countable :=
    (((G.image Segment.level).finite_toSet.countable.union X.finite_toSet.countable).union
      Y.finite_toSet.countable).union hW
  refine ⟨Z, size, fun p hp hx hy => ?_⟩
  have inside : p ∈ interior m.region := by
    by_contra no
    have boundary : p ∈ frontier m.region := ⟨subset_closure hp, no⟩
    obtain ⟨s, hs, ps⟩ := cover p boundary
    have level : s.level ∈ Z := Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ hs)))
    rcases point_on_line ps with eq | eq
    · exact hx (eq.symm ▸ level)
    · exact hy (eq.symm ▸ level)
  obtain ⟨t, ht, parts⟩ := event p inside
    (fun h => hx (Or.inl (Or.inl (Or.inr h)))) (fun h => hy (Or.inl (Or.inr h)))
  have allowed : t ∉ E := by
    intro he
    rcases avoid t he p ht with left | right
    · exact hx (Or.inr left)
    · exact hy (Or.inr right)
  refine ⟨t, allowed, ht, fun l u hl hu => ?_⟩
  exact ⟨(parts l u (hl.trans hu).le).2.1 ⟨hl, hu⟩,
    (parts l t hl.le).2.2 (Or.inl ⟨hl, rfl⟩),
    (parts t u hu.le).2.2 (Or.inr ⟨rfl, hu⟩)⟩

/-- Off a countable union of coordinate lines, a point in the frame has a
panel event outside the forbidden time set. The event is available on
both copies of the panel and cuts the two adjacent slices at their frontier. -/
theorem generic_panel {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    (E : Set ℝ) (count : E.Countable) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ interior (boxSet B), p.1 ∉ Z → p.2 ∉ Z →
      ∃ C ∈ A.U, ∃ t ∉ E, p ∈ (A.m C).cutAt t ∧ (∀ d, ((C,t),d) ∈ states r) ∧
        ∀ l u, l < t → t < u → p ∈ interior ((A.m C).part l u).region ∧
          p ∈ frontier ((A.m C).part l t).region ∧ p ∈ frontier ((A.m C).part t u).region := by
  classical
  choose! blocked size events using
    (fun C hc => generic_motion (A.valid C hc) E count)
  let Z := ⋃ C ∈ A.U, blocked C
  refine ⟨Z, A.finite.countable.biUnion size, fun p hp hx hy => ?_⟩
  obtain ⟨C, hc, inArea⟩ := A.cover p (interior_subset hp)
  have inPanel : p ∈ (A.m C).region := by rwa [A.region C hc]
  have localX : p.1 ∉ blocked C := fun h => hx (Set.mem_iUnion₂.mpr ⟨C, hc, h⟩)
  have localY : p.2 ∉ blocked C := fun h => hy (Set.mem_iUnion₂.mpr ⟨C, hc, h⟩)
  obtain ⟨t, ht, cut, parts⟩ := events C hc p inPanel localX localY
  have timeInside : t ∈ Set.Ioo (r.R.lo C) (r.R.hi C) := by
    by_contra outside
    rw [r.range.tails C hc t outside] at cut
    exact cut.elim
  exact ⟨C, hc, t, ht, cut, fun _ => ⟨hc, timeInside.1.le, timeInside.2.le⟩, parts⟩

/-- Every nonempty open planar set contains a point avoiding any countable
collection of horizontal and vertical coordinate lines. -/
theorem generic_open_point {U : Region} (openU : IsOpen U) (nonempty : U.Nonempty)
    {Z : Set ℝ} (count : Z.Countable) : ∃ p ∈ U, p.1 ∉ Z ∧ p.2 ∉ Z := by
  obtain ⟨⟨a,b⟩, hp⟩ := nonempty
  obtain ⟨X,Y,openX,ha,openY,hb,box⟩ := mem_nhds_prod_iff'.mp (openU.mem_nhds hp)
  have dense := count.dense_compl ℝ
  obtain ⟨u, hu, avoidU⟩ := dense.inter_open_nonempty X openX ⟨a,ha⟩
  obtain ⟨v, hv, avoidV⟩ := dense.inter_open_nonempty Y openY ⟨b,hb⟩
  exact ⟨(u,v), box ⟨hu,hv⟩, avoidU, avoidV⟩

end Lax610153Proofs
