import Lax610153.PanelLemma
import Lax610153Proofs.ChainPorts
import Lax610153Proofs.SupportPort
import Lax610153Proofs.PortBoundary
import Lax610153Proofs.Protrusions

/-!
# Assembling the panel lemma
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}

theorem tip_in_arm (e : Tip) (hx : x ∈ Set.Ioo e.rod.bar.lo e.rod.bar.hi) :
    ray e 0 ∈ arm e x := by
  refine ⟨tipCoord e,?_,?_⟩
  · cases he : e.high <;> simp [PathTo,tipCoord,he,hx.1,hx.2]
  · simp [ray,tipCoord,position]

theorem support_on_chain (c : Plan B D M E F L)
    (hc : C ∈ blocks F L (good B M E L F)) (hw : w ∈ E) (iw : w.tip.rod ∉ M)
    (bx : AtBase M w.tip.rod x) (held : supported w.tip x (area C)) :
    C ∈ chains (good B M E L F) (Join L) := by
  rcases hc with chain | ⟨R,hr,rfl⟩
  · exact chain
  have hp := held.1 (tip_in_arm _ (arm_base_inside c hw iw bx))
  exact (Set.disjoint_left.mp (singleton_clear ((c.tiles R).mp hr.1)) hp
    (Set.mem_iUnion₂.mpr ⟨_,in_plan c hw,ray_origin _⟩)).elim

theorem assemble_panels (c : Plan B D M E F L) (ne : M.Nonempty) :
    ∃ P, PanelTiling B D M E F (blocks F L (good B M E L F)) P := by
  let G := good B M E L F
  let P (C : Set Cell) := {i ∈ ports C M | C ∈ chains G (Join L)}
  have til := grouped_tiling c
  have fin : M.Finite := c.diagram.finite.subset c.spines.sub
  refine ⟨P,til,group_count c ne,fun _ hc => open_group_clear c ne hc,?_,?_,?_,?_,
    missed_bound c ne,fun _ hc => protrusion_bound c ne hc⟩
  · intro C _
    have fp : (ports C M).Finite := fin.subset fun _ hi => hi.1
    refine ⟨fp.sep _,?_⟩
    by_cases ch : C ∈ chains G (Join L)
    · exact (Set.ncard_le_ncard (show P C ⊆ ports C M from fun _ hi => hi.1) fp).trans
        (ports_bound c ne ch)
    · simp [P,ch]
  · intro C _ i hi
    exact ⟨hi.1.1,port_interval c ne hi.2 hi.1,port_one_side c ne hi.2 hi.1,
      fun _ ht => port_frontier c ne hi.2 hi.1.1 ht⟩
  · intro C hc K hk diff i _ _ bank
    exact ports_apart c (block_sub c hc) (block_sub c hk) (til.distinct hc hk diff) bank
  · intro w hw iw x bx C hc held
    have ch := support_on_chain c hc hw iw bx held
    obtain ⟨i,hi,rest⟩ := supported_at_port c ne ch hw iw bx held
    exact ⟨i,⟨hi,ch⟩,rest⟩

end Lax610153Proofs
