import Lax610153.Tiling

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking

private theorem endpoint_iff {l r x : ℝ} (hx : x ∈ Set.Icc l r) :
    x ∉ Set.Ioo l r ↔ x ∈ ({l, r} : Set ℝ) := by
  simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases lt_or_eq_of_le hx.1 with hl | hl
    · rcases lt_or_eq_of_le hx.2 with hr | hr
      · exact (h ⟨hl, hr⟩).elim
      · exact Or.inr hr
    · exact Or.inl hl.symm
  · rintro (rfl | rfl) <;> simp

private theorem rim_products (B : Box ℝ) :
    rim B = (({B.x.lo, B.x.hi} : Set ℝ) ∩ Set.Icc B.x.lo B.x.hi) ×ˢ Set.Icc B.y.lo B.y.hi ∪
      Set.Icc B.x.lo B.x.hi ×ˢ (({B.y.lo, B.y.hi} : Set ℝ) ∩ Set.Icc B.y.lo B.y.hi) := by
  ext p
  simp only [rim, boxSet, openBox, Set.mem_sdiff, Set.mem_prod, Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    by_cases hxo : p.1 ∈ Set.Ioo B.x.lo B.x.hi
    · exact Or.inr ⟨hx, (endpoint_iff hy).mp (fun hyo => h ⟨hxo, hyo⟩), hy⟩
    · exact Or.inl ⟨⟨(endpoint_iff hx).mp hxo, hx⟩, hy⟩
  · rintro (⟨⟨hxe, hx⟩, hy⟩ | ⟨hx, hye, hy⟩)
    · exact ⟨⟨hx, hy⟩, fun h => (endpoint_iff hx).mpr hxe h.1⟩
    · exact ⟨⟨hx, hy⟩, fun h => (endpoint_iff hy).mpr hye h.2⟩

private theorem shadow_prod_closed (a b : ℝ) (X Y : Set ℝ) (hY : IsClosed Y) :
    IsClosed (shadow (X ×ˢ Y) a b) := by
  by_cases h : ∃ x ∈ Set.Ioo a b, x ∈ X
  · obtain ⟨x, hx, hX⟩ := h
    have hEq : shadow (X ×ˢ Y) a b = Y := by
      ext y
      exact ⟨fun ⟨_, _, hm⟩ => hm.2, fun hy => ⟨x, hx, ⟨hX, hy⟩⟩⟩
    rw [hEq]
    exact hY
  · have hEq : shadow (X ×ˢ Y) a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨x, hx, hm⟩
      exact h ⟨x, hx, hm.1⟩
    rw [hEq]
    exact isClosed_empty

private theorem shadow_union (W V : Region) (a b : ℝ) :
    shadow (W ∪ V) a b = shadow W a b ∪ shadow V a b := by
  ext y
  constructor
  · rintro ⟨x, hx, hw | hv⟩
    · exact Or.inl ⟨x, hx, hw⟩
    · exact Or.inr ⟨x, hx, hv⟩
  · rintro (⟨x, hx, hw⟩ | ⟨x, hx, hv⟩)
    · exact ⟨x, hx, Or.inl hw⟩
    · exact ⟨x, hx, Or.inr hv⟩

private theorem shadow_biUnion (F : Set Segment) (a b : ℝ) :
    shadow (⋃ s ∈ F, points s) a b = ⋃ s ∈ F, shadow (points s) a b := by
  ext y
  constructor
  · rintro ⟨x, hx, hw⟩
    obtain ⟨s, hs, hp⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion₂.mpr ⟨s, hs, x, hx, hp⟩
  · intro h
    obtain ⟨s, hs, x, hx, hp⟩ := Set.mem_iUnion₂.mp h
    exact ⟨x, hx, Set.mem_iUnion₂.mpr ⟨s, hs, hp⟩⟩

theorem shadow_closed {B : Box ℝ} {F : Set Segment} (hf : F.Finite) (a b : ℝ) :
    IsClosed (shadow (rim B ∪ ⋃ s ∈ F, points s) a b) := by
  rw [shadow_union, rim_products, shadow_union, shadow_biUnion]
  refine ((shadow_prod_closed a b _ _ isClosed_Icc).union
    (shadow_prod_closed a b _ _ ((isClosed_singleton.union isClosed_singleton).inter isClosed_Icc))).union ?_
  · exact hf.isClosed_biUnion fun s _ => by
      cases hs : s.vertical
      · simpa only [points, hs, Bool.false_eq_true, if_false, trace] using
          (shadow_prod_closed a b (Set.Icc s.lo s.hi) {s.level} isClosed_singleton)
      · simpa only [points, hs, if_true] using
          (shadow_prod_closed a b {s.level} (Set.Icc s.lo s.hi) isClosed_Icc)

theorem wall_levels (B : Box ℝ) {F : Set Segment} (hf : F.Finite) :
    ∃ X Y : Set ℝ, X.Finite ∧ Y.Finite ∧ ∀ p ∈ rim B ∪ ⋃ s ∈ F, points s,
      p.1 ∈ X ∨ p.2 ∈ Y := by
  let levels := ⋃ s ∈ F, ({s.level} : Set ℝ)
  have hLevels : levels.Finite := hf.biUnion fun s _ => Set.finite_singleton s.level
  refine ⟨{B.x.lo, B.x.hi} ∪ levels, {B.y.lo, B.y.hi} ∪ levels,
    ((Set.finite_singleton _).insert _).union hLevels,
    ((Set.finite_singleton _).insert _).union hLevels, ?_⟩
  rintro p (hrim | hseg)
  · rw [rim_products] at hrim
    rcases hrim with hh | hv
    · exact Or.inl (Or.inl hh.1.1)
    · exact Or.inr (Or.inl hv.2.1)
  · obtain ⟨s, hs, hp⟩ := Set.mem_iUnion₂.mp hseg
    cases hv : s.vertical
    · simp only [points, hv, Bool.false_eq_true, if_false, trace, Set.mem_prod] at hp
      exact Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, hp.2⟩))
    · simp only [points, hv, if_true, Set.mem_prod] at hp
      exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨s, hs, hp.1⟩))

end Lax610153Proofs
