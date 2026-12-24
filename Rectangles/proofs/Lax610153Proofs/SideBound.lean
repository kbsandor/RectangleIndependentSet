import Lax610153Proofs.Junctions
import Lax610153Proofs.AxisCross
import Lax610153Proofs.FewComponents
import Lax610153Proofs.LineCover
import Lax610153Proofs.Recording

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Lines Lax610153.Tiling

private theorem unique_support (h : Diagram B D) {s : Segment} {i j : Rod}
    (hi : i ∈ D) (hj : j ∈ D) (a : onLine s i.bar) (b : onLine s j.bar) : i = j := by
  by_contra ne
  apply no_parallel (h.generic i hi j hj ne) (a.1.trans b.1.symm) 0 0
  simp only [along, a.1, b.1, a.2, b.2]

/-- A straight wall segment that enters the open frame lies on one
extended rod. Crossings and end contacts alone cannot cover an interval. -/
theorem side_carrier (h : Diagram B D) (hist : Drawn B D E) (s : Segment)
    (sub : points s ⊆ walls B D E) (inside : ∃ p ∈ points s, p ∈ openBox B) :
    ∃ i ∈ D, onLine s i.bar ∧ points s ⊆ extended i E := by
  let A := {i ∈ D | onLine s i.bar}
  let K := ⋃ i ∈ A, extended i E
  have hc : IsClosed K := (h.finite.sep _).isClosed_biUnion fun _ _ => extended_closed hist _
  let X := ({B.x.lo,B.x.hi,B.y.lo,B.y.hi} : Set ℝ) ∪ (fun i : Rod => i.bar.level) '' D
  have hx : X.Finite := by
    apply Set.Finite.union _ (h.finite.image _)
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  have cover : points s ⊆ K := by
    apply line_cover hc hx
    intro x hx'
    rcases old_wall_lines hist (sub (along_mem.mpr hx')) with fr | ⟨i,hi,hp⟩
    · exact Or.inr (Or.inl (along_rim fr inside))
    obtain ⟨y,eq⟩ := extended_line hp
    rcases along_cross eq.symm with same | cross
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i,⟨hi,same⟩,hp⟩)
    · exact Or.inr (Or.inr ⟨i,hi,cross.symm⟩)
  obtain ⟨p,hp,_⟩ := inside
  obtain ⟨i,⟨hi,same⟩,_⟩ := Set.mem_iUnion₂.mp (cover hp)
  refine ⟨i,hi,same,?_⟩
  intro z hz
  obtain ⟨j,⟨hj,same'⟩,hz'⟩ := Set.mem_iUnion₂.mp (cover hz)
  exact (unique_support h hj hi same' same) ▸ hz'

theorem two_stops (hist : Drawn B D E) (i : Rod) :
    (stops i E).Finite ∧ (stops i E).ncard ≤ 2 := by
  let F := {w ∈ E | w.tip.rod = i}
  have hf : F.Finite := (drawn_info hist).1.sep _
  have inj : Set.InjOn (fun w : Stroke => w.tip.high) F := by
    intro w hw v hv he
    apply (drawn_info hist).2.2 hw.1 hv.1
    have e := hw.2.trans hv.2.symm
    exact congrArg₂ Tip.mk e he
  have hle : F.ncard ≤ 2 := by
    rw [← inj.ncard_image]
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
  exact ⟨hf.image _,(Set.ncard_image_le (s := F) (f := fun w => ray w.tip w.len) hf).trans hle⟩

theorem rod_contacts (h : Diagram B D) (hist : Drawn B D E) (i : Rod) :
    drawing D ∩ extended i E ⊆ points i.bar ∪ stops i E := by
  rintro p ⟨hd,original | more⟩
  · exact Or.inl original
  obtain ⟨v,⟨hv,eq⟩,t,ht,rfl⟩ := Set.mem_iUnion₂.mp more
  subst i
  rcases ht.1.eq_or_lt with h0 | pos
  · subst t
    exact Or.inl (ray_origin _)
  rcases ht.2.eq_or_lt with last | lt
  · exact Or.inr ⟨v,⟨hv,rfl⟩,by rw [last]⟩
  obtain ⟨_,_,_,he,_,hf⟩ := drawn_first hist hv
  exact (first_clear h he hf t ⟨pos,lt⟩ (Or.inl (Or.inr hd))).elim

/-- The comb intersection on a wall is one interval and at most
two other points. This counts contacts in the actual plane. -/
theorem side_components (h : Diagram B D) (hist : Drawn B D E) (s : Segment)
    (sub : points s ⊆ walls B D E) :
    AtMostComponents (drawing D ∩ points s) 3 := by
  by_cases inside : ∃ p ∈ points s, p ∈ openBox B
  · obtain ⟨i,hi,_,hs⟩ := side_carrier h hist s sub inside
    have s0 : points i.bar ∩ points s ⊆ drawing D ∩ points s :=
      fun _ hp => ⟨Set.mem_iUnion₂.mpr ⟨i,hi,hp.1⟩,hp.2⟩
    have cover : drawing D ∩ points s ⊆ (points i.bar ∩ points s) ∪ stops i E := by
      intro p hp
      exact (rod_contacts h hist i ⟨hp.1,hs hp.2⟩).imp_left fun hi' => ⟨hi',hp.2⟩
    obtain ⟨C,hc,hcov⟩ := few_components s0 (contact_connected _ _) (two_stops hist i).1 cover
    exact ⟨C,hc.trans (Nat.succ_le_succ (two_stops hist i).2),hcov⟩
  · refine ⟨∅,by simp,?_⟩
    rintro p ⟨hd,hs⟩
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hd
    exact (inside ⟨p,hs,h.inside i hi hp⟩).elim

theorem wall_free_bound {ι : Type} [DecidableEq ι] {S : ι → Segment}
    {q : State ι} {g : Rules ι} {d : ℕ} (h : Recorded S B q D)
    (hd : 0 < d) (stop : Stopped S B g d q) (hist : Drawn B D E)
    (s : Segment) (sub : points s ⊆ walls B D E) :
    (contacts S q.free s).card ≤ 4 * (d + 2) := by
  have hk := side_components h.diagram hist s sub
  rw [h.exactUnion] at hk
  exact after_threshold_components h.valid hd stop s hk

end Lax610153Proofs
