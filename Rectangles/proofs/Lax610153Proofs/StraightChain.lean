import Lax610153Proofs.DirectedJoin
import Lax610153Proofs.ParallelJoin
import Lax610153Proofs.StraightUnion

/-!
# Parallel chains, including a frame side
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}
variable {o l r : Point} {a : Dir} {v : Bool}

theorem straight_chain (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (no : ¬ HasAxis M (labelsOf (L R)) (!v)) :
    ∃ l r b t, Straight C L v l r b t := by
  have none (Q) (hq : Q ∈ C) : ¬HasAxis M (labelsOf (L Q)) (!v) := by
    rwa [← at_label_pair c ne hc hr hq]
  have eq := chain_invariant hc (fun Q => normalAxis Q v) hr
    (fun Q hq T ht j => section_join c ne (regular_sub hc hq) (regular_sub hc ht) (none Q hq) j)
  refine ⟨(normalAxis R v).lo,(normalAxis R v).hi,straight_of_section c ne hc ?_ ?_⟩
  · intro Q hq
    rw [eq Q hq]
    exact ⟨rfl,rfl⟩
  · intro Q hq
    have rg := regular_sub hc hq
    have two := good_two c ne rg
    obtain ⟨d,e,de,cls,_⟩ := two_changes two
    have hd := (cls d).mpr (Or.inl rfl)
    have he := (cls e).mpr (Or.inr rfl)
    exact (jump_span (v := v) ((c.tiles Q).mp rg.1).size two hd he de).1
      ((parallel_sides c ne rg (none Q hq)).1 d e hd he de)

end Lax610153Proofs
