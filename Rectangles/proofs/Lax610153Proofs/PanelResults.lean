import Lax610153Proofs.SideBound
import Lax610153Proofs.TipCount

/-!
# Rectangular tiling before grouping into panels

The starting state can be the empty drawing from record_initial or
a recording retained from a previous threshold. The chosen extensions
are positive and stop at first contact by the definition of Drawn.
The rectangle count and the grouping into chains are separate questions.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Lines Lax610153.Tiling Lax610153.Rotate

theorem complete_extensions (size : proper B) (h : Diagram B D) :
    ∃ E, Complete B D E ∧ Tiled B (walls B D E) ∧ IsConnected (walls B D E) ∧
      Set.InjOn (fun w : Stroke => ray w.tip w.len) E ∧ E.ncard = 2 * D.ncard := by
  obtain ⟨E,done⟩ := draw_all h
  have corner : (B.x.lo,B.y.lo) ∈ rim B :=
    ⟨⟨⟨le_rfl,size.1.le⟩,le_rfl,size.2.le⟩,fun p => lt_irrefl _ p.1.1⟩
  exact ⟨E,done,extended_tiling size h done,
    ⟨⟨_,Or.inl (Or.inl corner)⟩,extended_connected size h done⟩,
    stop_injective h done.1,tip_count h done⟩

/-- Lines 297–312 and the free-contact estimate of lines 355–359 for
every straight portion of the extended walls. -/
theorem threshold_tiling {ι : Type} [DecidableEq ι] {S : ι → Segment}
    {q : State ι} {d : ℕ} (g : Rules ι) (size : proper B) (hd : 0 < d)
    (h : Recorded S B q D) :
    ∃ r F E, Relation.ReflTransGen (Step S B g d) q r ∧ D ⊆ F ∧
      Recorded S B r F ∧ Stopped S B g d r ∧ Keeps D F ∧ Complete B F E ∧
      Tiled B (walls B F E) ∧ IsConnected (walls B F E) ∧
      ∀ s : Segment, points s ⊆ walls B F E → (contacts S r.free s).card ≤ 4 * (d + 2) := by
  obtain ⟨r,F,path,sub,h',stop,keep⟩ := record_threshold g hd h
  obtain ⟨E,done,tiles,connected,_⟩ := complete_extensions size h'.diagram
  exact ⟨r,F,E,path,sub,h',stop,keep,done,tiles,connected,wall_free_bound h' hd stop done.1⟩

/-- In particular one can start from just the input, with no recording
or extension-order assumptions. -/
theorem initial_tiling {ι : Type} [DecidableEq ι] {S : ι → Segment} {A : Finset ι}
    {d : ℕ} (g : Rules ι) (size : proper B) (hd : 0 < d) (h : Free S A B) :
    ∃ r D M E, Relation.ReflTransGen (Step S B g d) ⟨A, ∅⟩ r ∧
       Recorded S B r D ∧ Stopped S B g d r ∧ SpinesOf D M ∧ Complete B D E ∧
       Tiled B (walls B D E) ∧ IsConnected (walls B D E) ∧
       ∀ s : Segment, points s ⊆ walls B D E → (contacts S r.free s).card ≤ 4 * (d+2) := by
  obtain ⟨r,D,E,path,_,rec',stop,keeps,rest⟩ := threshold_tiling g size hd (record_initial h)
  obtain ⟨M,_,hm⟩ := keeps ∅ spines_empty
  exact ⟨r,D,M,E,path,rec',stop,hm,rest⟩

end Lax610153Proofs
