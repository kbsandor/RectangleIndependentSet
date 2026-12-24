import Lax610153Proofs.Rays
import Lax610153Proofs.RayFrame
import Lax610153Proofs.RayInk
import Lax610153Proofs.GapSep
import Lax610153Proofs.CombInvariant

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}

theorem tips_finite (h : D.Finite) : (tips D).Finite := by
  have eq : tips D = (fun p : Rod × Bool => Tip.mk p.1 p.2) '' (D ×ˢ Set.univ) := by
    ext e
    constructor
    · intro he
      exact ⟨(e.rod, e.high), ⟨he, Set.mem_univ _⟩, rfl⟩
    · rintro ⟨⟨i,b⟩, ⟨hi,_⟩, rfl⟩
      exact hi
  rw [eq]
  exact (h.prod (Set.finite_univ)).image _

theorem drawn_info (hist : Drawn B D E) :
    E.Finite ∧ Stroke.tip '' E ⊆ tips D ∧ Set.InjOn Stroke.tip E := by
  induction hist with
  | start => simp
  | @next E w _ hw hf _ ih =>
    refine ⟨ih.1.insert _, ?_, ?_⟩
    · rw [Set.image_insert_eq]
      exact Set.insert_subset hw ih.2.1
    · rintro a (rfl | ha) b (rfl | hb) he
      · rfl
      · exact (hf ⟨b, hb, he.symm⟩).elim
      · exact (hf ⟨a, ha, he⟩).elim
      · exact ih.2.2 ha hb he

theorem rim_closed (B : Box ℝ) : IsClosed (rim B) :=
  (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)

theorem ink_closed (w : Stroke) : IsClosed (ink w) :=
  (isCompact_Icc.image (ray_continuous w.tip)).isClosed

theorem target_closed (B : Box ℝ) (hd : D.Finite) (he : E.Finite) (e : Tip) :
    IsClosed (target B D E e) :=
  ((rim_closed B).union ((hd.sep _).isClosed_biUnion fun i _ => points_closed i.bar)).union
    (he.isClosed_biUnion fun w _ => ink_closed w)

/-- Previous closed extensions cannot contain a tip still awaiting its turn.
The zero parameter is absent from the permitted target before minimization. -/
theorem start_clear (h : Diagram B D) (hist : Drawn B D E)
    (he : e ∈ tips D) (fresh : e ∉ Stroke.tip '' E) : ray e 0 ∉ target B D E e := by
  rintro ((rimHit | other) | old)
  · exact rimHit.2 (h.inside e.rod he (ray_origin e))
  · obtain ⟨j, ⟨hj, diff⟩, hit⟩ := Set.mem_iUnion₂.mp other
    exact Set.disjoint_left.mp (h.apart j hj e.rod he diff) hit (ray_origin e)
  · obtain ⟨w, hw, t, ht, eq⟩ := Set.mem_iUnion₂.mp old
    have hw' := (drawn_info hist).2.1 (Set.mem_image_of_mem Stroke.tip hw)
    exact ray_misses_tip h hw' he (fun ne => fresh ⟨w, hw, ne⟩) ht.1 eq

theorem next_extension (h : Diagram B D) (hist : Drawn B D E)
    (he : e ∈ tips D) (fresh : e ∉ Stroke.tip '' E) :
    ∃ w : Stroke, w.tip = e ∧ First B D E w := by
  obtain ⟨r, hr, rimHit, _⟩ := ray_frame (e := e) (h.inside e.rod he)
  have hc := (target_closed B h.finite (drawn_info hist).1 e).preimage (ray_continuous e)
  obtain ⟨t, ht, hit, clear⟩ := first_contact hc (start_clear h hist he fresh)
    hr (Or.inl (Or.inl rimHit))
  exact ⟨⟨e, t, ht.1⟩, rfl, hit, clear⟩

theorem first_unique {v : Stroke} (hw : First B D E w) (hv : First B D E v)
    (eq : w.tip = v.tip) : w = v := by
  obtain ⟨e,t,ht⟩ := w
  obtain ⟨f,u,hu⟩ := v
  change e = f at eq
  subst f
  rcases lt_trichotomy t u with lt | rfl | gt
  · exact (hv.2 t ⟨ht.le, lt⟩ hw.1).elim
  · rfl
  · exact (hw.2 u ⟨hu.le, gt⟩ hv.1).elim

theorem first_within_frame (h : Diagram B D) (he : w.tip ∈ tips D) (hw : First B D E w) :
    ink w ⊆ boxSet B ∧ ∀ t ∈ Set.Ico 0 w.len, ray w.tip t ∈ openBox B := by
  obtain ⟨r, hr, hrim, inside⟩ := ray_frame (e := w.tip) (h.inside w.tip.rod he)
  have le : w.len ≤ r := le_of_not_gt fun lt => hw.2 r ⟨hr.le, lt⟩ (Or.inl (Or.inl hrim))
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    rcases (ht.2.trans le).eq_or_lt with eq | lt
    · exact eq.symm ▸ hrim.1
    · have hp := inside t ⟨ht.1,lt⟩
      exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
  · exact fun t ht => inside t ⟨ht.1, ht.2.trans_le le⟩

theorem first_clear (h : Diagram B D) (he : w.tip ∈ tips D) (hw : First B D E w) :
    ∀ t ∈ Set.Ioo 0 w.len, ray w.tip t ∉ walls B D E := by
  intro t ht
  have clear := hw.2 t ⟨ht.1.le, ht.2⟩
  rintro ((fr | rod) | old)
  · exact clear (Or.inl (Or.inl fr))
  · obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp rod
    by_cases eq : i.label = w.tip.rod.label
    · exact no_self_hit h he ht.1 (Set.mem_iUnion₂.mpr ⟨i, ⟨hi,eq⟩, hp⟩)
    · exact clear (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, ⟨hi,eq⟩, hp⟩)))
  · exact clear (Or.inr old)

theorem first_on_wall (hw : First B D E w) : ray w.tip w.len ∈ walls B D E := by
  rcases hw.1 with (fr | rod) | old
  · exact Or.inl (Or.inl fr)
  · obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp rod
    exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi.1, hp⟩))
  · exact Or.inr old

/-- Any subset of the tips can be processed, in particular all of them. -/
theorem draw_subset (h : Diagram B D) {T : Set Tip} (ht : T ⊆ tips D) :
    ∃ E, Drawn B D E ∧ Stroke.tip '' E = T := by
  have finite := (tips_finite h.finite).subset ht
  induction T, finite using Set.Finite.induction_on with
  | empty => exact ⟨∅, .start, Set.image_empty _⟩
  | @insert e T he _ ih =>
    obtain ⟨he', sub⟩ := Set.insert_subset_iff.mp ht
    obtain ⟨E, hist, eq⟩ := ih sub
    have fresh : e ∉ Stroke.tip '' E := eq.symm ▸ he
    obtain ⟨w, rfl, first⟩ := next_extension h hist he' fresh
    exact ⟨insert w E, .next hist he' fresh first, by rw [Set.image_insert_eq, eq]⟩

theorem draw_all (h : Diagram B D) : ∃ E, Complete B D E :=
  draw_subset h (Set.Subset.refl _)

end Lax610153Proofs
