import Lax610153Proofs.WallLines
import Lax610153Proofs.RimHit

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Lines Lax610153.Tiling

/-- No new stopping point coincides with an old one. An earlier stop on
the frame would force parallelism. At an interior stop both orientations
are already represented, excluding either orientation for a new arrival. -/
theorem misses_old_stops (h : Diagram B D) (hist : Drawn B D E)
    (he : e ∈ tips D) (fresh : e ∉ Stroke.tip '' E) {t : ℝ} (ht : 0 < t) :
    ray e t ∉ endpoints E := by
  rintro ⟨v,hv,eq⟩
  have hv' : v.tip ∈ tips D := (drawn_info hist).2.1 (Set.mem_image_of_mem _ hv)
  have old : ray e t ∈ extended v.tip.rod E := eq ▸ stop_on_line hv
  have ne := (contact_direction h hist he fresh ht hv' old).2
  rcases old_stop_target h hist hv with rimHit | ⟨i,hi,hp,perp⟩
  · exact ne (rim_perpendicular_impossible (h.inside _ hv') (h.inside _ he) rimHit eq).symm
  · have ne' := (contact_direction h hist he fresh ht hi (eq ▸ hp)).2
    cases a : e.rod.bar.vertical <;> cases b : v.tip.rod.bar.vertical <;>
      cases c : i.bar.vertical <;> simp_all

theorem stop_injective (h : Diagram B D) (hist : Drawn B D E) :
    Set.InjOn (fun v : Stroke => ray v.tip v.len) E := by
  induction hist with
  | start => exact Set.injOn_empty _
  | @next F v old he fresh _ ih =>
    have no := misses_old_stops h old he fresh v.pos
    rintro a (rfl | ha) b (rfl | hb) eq
    · rfl
    · exact (no ⟨b,hb,eq.symm⟩).elim
    · exact (no ⟨a,ha,eq⟩).elim
    · exact ih ha hb eq

/-- The interior receiving line is unique, carries a different label,
and is perpendicular to the incoming stroke. -/
theorem receiving_rod (h : Diagram B D) (hist : Drawn B D E)
    (he : w.tip ∈ tips D) (fresh : w.tip ∉ Stroke.tip '' E) (hw : First B D E w)
    (off : ray w.tip w.len ∉ rim B) :
    ∃! i : Rod, i ∈ D ∧ ray w.tip w.len ∈ extended i E ∧
      w.tip.rod.label ≠ i.label ∧ w.tip.rod.bar.vertical ≠ i.bar.vertical := by
  obtain ⟨i,hi,hp⟩ := (old_wall_lines hist (first_on_wall hw)).resolve_left off
  have dir := contact_direction h hist he fresh w.pos hi hp
  refine ⟨i,⟨hi,hp,dir⟩,?_⟩
  rintro j ⟨hj,hj',_,ne⟩
  apply one_direction h hj hi hj' hp
  have ne' := dir.2
  cases a : w.tip.rod.bar.vertical <;> cases b : j.bar.vertical <;>
    cases c : i.bar.vertical <;> simp_all

/-- The extension stops strictly inside an old straight piece or on
the frame. In particular it cannot end at any unprocessed tip. -/
theorem receiving_interior (h : Diagram B D) (hist : Drawn B D E)
    (he : w.tip ∈ tips D) (fresh : w.tip ∉ Stroke.tip '' E) (hw : First B D E w) :
    ray w.tip w.len ∈ rim B ∨
    (∃ i ∈ D, ∃ x ∈ Set.Ioo i.bar.lo i.bar.hi, along i.bar x = ray w.tip w.len) ∨
    ∃ v ∈ E, ∃ t ∈ Set.Ioo 0 v.len, ray v.tip t = ray w.tip w.len := by
  rcases wall_decompose hist (first_on_wall hw) with fr | rod | old
  · exact Or.inl fr
  · obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp rod
    obtain ⟨x,hx,hp⟩ := on_rod hp
    have diff := (contact_direction h hist he fresh w.pos hi
      (Or.inl (show ray w.tip w.len ∈ points i.bar from hp ▸ along_mem.mpr hx))).1
    have miss (b : Bool) : ray w.tip w.len ≠ ray ⟨i,b⟩ 0 :=
      ray_misses_tip h he hi (fun eq => diff (congrArg (fun e => e.rod.label) eq)) w.pos.le
    rcases hx.1.eq_or_lt with lo | hl
    · subst x
      exact (miss false (by simpa [ray,position] using hp.symm)).elim
    rcases hx.2.eq_or_lt with up | hr
    · subst x
      exact (miss true (by simpa [ray,position] using hp.symm)).elim
    exact Or.inr (Or.inl ⟨i,hi,x,⟨hl,hr⟩,hp⟩)
  · exact Or.inr (Or.inr old)

end Lax610153Proofs
