import Lax610153.Tiling
import Lax610153Proofs.FirstContact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Tiling

theorem wall_segments (h : Diagram B D) (hist : Drawn B D E) :
    ∃ F : Set Segment, F.Finite ∧ walls B D E = rim B ∪ ⋃ s ∈ F, points s := by
  choose f hf using ink_segment
  refine ⟨Rod.bar '' D ∪ f '' E, (h.finite.image _).union ((drawn_info hist).1.image _), ?_⟩
  ext p
  simp only [walls, drawing, Set.mem_union, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ((hp | ⟨i, hi, hp⟩) | ⟨w, hw, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨i.bar, Or.inl ⟨i, hi, rfl⟩, hp⟩
    · exact Or.inr ⟨f w, Or.inr ⟨w, hw, rfl⟩, (hf w).1 ▸ hp⟩
  · rintro (hp | ⟨s, (⟨i, hi, rfl⟩ | ⟨w, hw, rfl⟩), hp⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr ⟨i, hi, hp⟩)
    · exact Or.inr ⟨w, hw, (hf w).1.symm ▸ hp⟩

/-- A stroke adds only its open portion to the walls. Its start is on
an original rod, its end on a wall that already existed. -/
theorem wall_decompose (hist : Drawn B D E) {p : Point} (hp : p ∈ walls B D E) :
    p ∈ rim B ∨ p ∈ drawing D ∨
      ∃ w ∈ E, ∃ t ∈ Set.Ioo 0 w.len, ray w.tip t = p := by
  induction hist with
  | start =>
    simpa [walls, or_assoc] using hp
  | @next E w _ he _ hf ih =>
    have old (h : p ∈ walls B D E) :
        p ∈ rim B ∨ p ∈ drawing D ∨
        ∃ v ∈ insert w E, ∃ t ∈ Set.Ioo 0 v.len, ray v.tip t = p := by
      rcases ih h with fr | rod | ⟨v, hv, rest⟩
      · exact Or.inl fr
      · exact Or.inr (Or.inl rod)
      · exact Or.inr (Or.inr ⟨v, Set.mem_insert_of_mem _ hv, rest⟩)
    rcases hp with base | extras
    · exact old (Or.inl base)
    obtain ⟨v, hv, hvp⟩ := Set.mem_iUnion₂.mp extras
    rcases hv with rfl | hv
    · obtain ⟨t, ht, eq⟩ := hvp
      rcases ht.1.eq_or_lt with hzero | hpos
      · subst t
        rw [← eq]
        exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨_, he, ray_origin _⟩))
      rcases ht.2.eq_or_lt with hlast | hlt
      · subst t
        exact old (eq ▸ first_on_wall hf)
      · exact Or.inr (Or.inr ⟨_, Set.mem_insert _ _, t, ⟨hpos,hlt⟩, eq⟩)
    · exact old (Or.inr (Set.mem_iUnion₂.mpr ⟨v,hv,hvp⟩))

private theorem along_through {s : Segment} {x : ℝ} {W : Region}
    (h : ∃ l r : ℝ, l < x ∧ x < r ∧ ∀ t ∈ Set.Ioo l r, along s t ∈ W) :
    Through W (along s x) := by
  cases hv : s.vertical
  · left
    simpa only [along, hv, Bool.false_eq_true, if_false] using h
  · right
    simpa only [along, hv, if_true] using h

private theorem completed_tip (done : Complete B D E) (he : e ∈ tips D) :
    Through (walls B D E) (ray e 0) := by
  obtain ⟨w, hw, rfl⟩ := (show e ∈ Stroke.tip '' E from done.2.symm ▸ he)
  apply along_through
  obtain ⟨l,r,hl,hr,h⟩ := ink_joins w
  refine ⟨l,r,hl,hr, fun x hx => ?_⟩
  rcases h x hx with rod | extra
  · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨w.tip.rod,he,rod⟩))
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,hw,extra⟩)

theorem completed_no_ends (done : Complete B D E) : NoEnds B (walls B D E) := by
  intro p hp hit
  rcases wall_decompose done.1 hit with fr | rod | ⟨w, hw, t, ht, rfl⟩
  · exact (fr.2 hp).elim
  · obtain ⟨i,hi,hpi⟩ := Set.mem_iUnion₂.mp rod
    obtain ⟨x,hx,rfl⟩ := on_rod hpi
    rcases hx.1.eq_or_lt with eq | hl
    · subst x
      simpa [ray,position] using completed_tip done (e := ⟨i,false⟩) hi
    rcases hx.2.eq_or_lt with eq | hr
    · subst x
      simpa [ray,position] using completed_tip done (e := ⟨i,true⟩) hi
    apply along_through
    exact ⟨_,_,hl,hr,fun u hu => Or.inl (Or.inr (Set.mem_iUnion₂.mpr
      ⟨i,hi,along_mem.mpr ⟨hu.1.le,hu.2.le⟩⟩))⟩
  · apply along_through
    obtain ⟨l,r,hl,hr,h⟩ := ink_interior w ht
    exact ⟨l,r,hl,hr,fun u hu => Or.inr (Set.mem_iUnion₂.mpr ⟨w,hw,h u hu⟩)⟩

end Lax610153Proofs
