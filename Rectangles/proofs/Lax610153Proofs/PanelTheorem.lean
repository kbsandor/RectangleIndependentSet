import Lax610153Proofs.Assemble
import Lax610153Proofs.Assignments

/-!
# Panels at a stopped threshold, §2.1 lines 297–361

See PanelLemma for the geometric conclusion and its explicit constants.
The free bound is for every straight segment in a panel boundary.
Any later cuts through the open panel require a separate argument.
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

variable {ι : Type} {S : ι → Segment} {q : State ι} {g : Rules ι} {d₀ : ℕ}

theorem panel_lemma [DecidableEq ι] (size : proper B) (hd : 0 < d₀)
    (h : Recorded S B q D) (m : SpinesOf D M) (ne : M.Nonempty)
    (stop : Stopped S B g d₀ q) :
    ∃ E F U P, Complete B D E ∧ PanelTiling B D M E F U P ∧
      ∀ C ∈ U, ∀ s : Segment, points s ⊆ frontier (area C) →
        (contacts S q.free s).card ≤ 4 * (d₀ + 2) := by
  obtain ⟨E,done⟩ := draw_all h.diagram
  obtain ⟨F,L,c⟩ := plan_exists size h.diagram m done
  obtain ⟨P,til⟩ := assemble_panels c ne
  refine ⟨E,F,_,P,done,til,?_⟩
  intro C hc s side
  exact wall_free_bound h hd stop done.1 s (side.trans (til.tiling.boundary C hc))

/-- From just the free input. The assertion for panels has the
manuscript's positive-spine condition. The drawing and the exact
identification of assigned segments are unconditional. -/
theorem panels_from_input [DecidableEq ι] {A : Finset ι} (g : Rules ι)
    (size : proper B) (hd : 0 < d₀) (h : Free S A B) :
    ∃ r D M, Relation.ReflTransGen (Step S B g d₀) ⟨A,∅⟩ r ∧
      Recorded S B r D ∧ Stopped S B g d₀ r ∧ SpinesOf D M ∧
      Rod.bar '' (D \ M) = S '' ((A : Set ι) \ (r.free : Set ι)) ∧
      (M.Nonempty → ∃ E F U P, Complete B D E ∧ PanelTiling B D M E F U P ∧
        ∀ C ∈ U, ∀ s : Segment, points s ⊆ frontier (area C) →
          (contacts S r.free s).card ≤ 4 * (d₀ + 2)) := by
  obtain ⟨r,D,M,path,_,_,rec',stop,m,eq⟩ :=
    assigned_threshold g hd (record_initial h) spines_empty
  exact ⟨r,D,M,path,rec',stop,m,by simpa using eq,
    fun ne => panel_lemma size hd rec' m ne stop⟩

end Lax610153Proofs
