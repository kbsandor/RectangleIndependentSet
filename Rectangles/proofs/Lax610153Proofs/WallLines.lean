import Lax610153.Lines
import Lax610153Proofs.Through
import Lax610153Proofs.RectangularTiling
import Lax610153Proofs.RimConnected
import Lax610153Proofs.WallConnected

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Lines Lax610153.Tiling

theorem drawn_first (hist : Drawn B D E) (hw : w ∈ E) :
    ∃ F ⊆ E, Drawn B D F ∧ w.tip ∈ tips D ∧ w.tip ∉ Stroke.tip '' F ∧ First B D F w := by
  induction hist with
  | start => exact hw.elim
  | @next F v old he fresh hf ih =>
    rcases hw with rfl | hw
    · exact ⟨F,Set.subset_insert _ _,old,he,fresh,hf⟩
    obtain ⟨U,hu,rest⟩ := ih hw
    exact ⟨U,hu.trans (Set.subset_insert _ _),rest⟩

theorem walls_in_frame (h : Diagram B D) (hist : Drawn B D E) :
    walls B D E ⊆ boxSet B := by
  rintro p ((fr | rod) | extra)
  · exact fr.1
  · obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp rod
    have hi' := h.inside i hi hp
    exact ⟨⟨hi'.1.1.le,hi'.1.2.le⟩,hi'.2.1.le,hi'.2.2.le⟩
  · obtain ⟨w,hw,hp⟩ := Set.mem_iUnion₂.mp extra
    obtain ⟨_,_,_,he,_,hf⟩ := drawn_first hist hw
    exact (first_within_frame h he hf).1 hp

theorem extended_connected (size : proper B) (h : Diagram B D) (done : Complete B D E) :
    IsPreconnected (walls B D E) :=
  wall_connected (extended_tiling size h done) (walls_in_frame h done.1) (box_connected B)
    (fun _ hp => rim_connected hp)

theorem extended_closed (hist : Drawn B D E) (i : Rod) : IsClosed (extended i E) :=
  (points_closed i.bar).union (((drawn_info hist).1.sep _).isClosed_biUnion fun w _ => ink_closed w)

theorem extended_line {i : Rod} {p : Point} (hp : p ∈ extended i E) :
    ∃ x, along i.bar x = p := by
  rcases hp with rod | extra
  · obtain ⟨x,_,hx⟩ := on_rod rod
    exact ⟨x,hx⟩
  obtain ⟨w,⟨_,eq⟩,t,_,rfl⟩ := Set.mem_iUnion₂.mp extra
  subst i
  exact ⟨position w.tip t,rfl⟩

theorem old_wall_lines (hist : Drawn B D E) {p : Point} (hp : p ∈ walls B D E) :
    p ∈ rim B ∨ ∃ i ∈ D, p ∈ extended i E := by
  rcases hp with (fr | rod) | extra
  · exact Or.inl fr
  · obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp rod
    exact Or.inr ⟨i,hi,Or.inl hp⟩
  obtain ⟨w,hw,hp⟩ := Set.mem_iUnion₂.mp extra
  exact Or.inr ⟨w.tip.rod,(drawn_info hist).2.1 (Set.mem_image_of_mem _ hw),
    Or.inr (Set.mem_iUnion₂.mpr ⟨w,⟨hw,rfl⟩,hp⟩)⟩

/-- A contact at positive distance can be only with a rod of a different
comb and perpendicular to the incoming ray. This includes previous ink. -/
theorem contact_direction (h : Diagram B D) (hist : Drawn B D E)
    (he : e ∈ tips D) (fresh : e ∉ Stroke.tip '' E)
    {t : ℝ} (ht : 0 < t) {i : Rod} (hi : i ∈ D) (hit : ray e t ∈ extended i E) :
    e.rod.label ≠ i.label ∧ e.rod.bar.vertical ≠ i.bar.vertical := by
  have different : e.rod.label ≠ i.label := by
    intro same
    rcases hit with rod | old
    · exact no_self_hit h he ht (Set.mem_iUnion₂.mpr ⟨i,⟨hi,same.symm⟩,rod⟩)
    obtain ⟨w,⟨hw,rfl⟩,u,hu,eq⟩ := Set.mem_iUnion₂.mp old
    have ne : e ≠ w.tip := fun hh => fresh ⟨w,hw,hh.symm⟩
    exact same_label_rays_apart h he (f := w.tip)
      ((drawn_info hist).2.1 (Set.mem_image_of_mem _ hw)) same ne ht.le hu.1 eq.symm
  obtain ⟨x,eq⟩ := extended_line hit
  have diff : e.rod ≠ i := fun eq => different (congrArg Rod.label eq)
  exact ⟨different,fun parallel => no_parallel (h.generic e.rod he i hi diff) parallel _ _ eq.symm⟩

theorem one_direction (h : Diagram B D) {i j : Rod} (hi : i ∈ D) (hj : j ∈ D)
    {p : Point} (a : p ∈ extended i E) (b : p ∈ extended j E)
    (eq : i.bar.vertical = j.bar.vertical) : i = j := by
  obtain ⟨x,hx⟩ := extended_line a
  obtain ⟨y,hy⟩ := extended_line b
  exact by_contra fun ne => no_parallel (h.generic i hi j hj ne) eq x y (hx.trans hy.symm)

theorem stop_on_line (hw : w ∈ E) :
    ray w.tip w.len ∈ extended w.tip.rod E :=
  Or.inr (Set.mem_iUnion₂.mpr ⟨w,⟨hw,rfl⟩,w.len,⟨w.pos.le,le_rfl⟩,rfl⟩)

theorem old_stop_target (h : Diagram B D) (hist : Drawn B D E) (hw : w ∈ E) :
    ray w.tip w.len ∈ rim B ∨ ∃ i ∈ D, ray w.tip w.len ∈ extended i E ∧
      w.tip.rod.bar.vertical ≠ i.bar.vertical := by
  obtain ⟨F,sub,old,he,fresh,hf⟩ := drawn_first hist hw
  rcases old_wall_lines old (first_on_wall hf) with fr | ⟨i,hi,hp⟩
  · exact Or.inl fr
  have dir := (contact_direction h old he fresh w.pos hi hp).2
  refine Or.inr ⟨i,hi,?_,dir⟩
  rcases hp with hp | ink
  · exact Or.inl hp
  obtain ⟨v,⟨hv,eq⟩,hv'⟩ := Set.mem_iUnion₂.mp ink
  exact Or.inr (Set.mem_iUnion₂.mpr ⟨v,⟨sub hv,eq⟩,hv'⟩)

end Lax610153Proofs
