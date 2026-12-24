import Lax610153Proofs.AreaPartition
import Lax610153Proofs.BlockCount
import Lax610153Proofs.ChainExit
import Lax610153Proofs.SpinePresence
import Lax610153Proofs.JoinBank
import Lax610153Proofs.TileSide
import Lax610153Proofs.HalfSpace
import Lax610153Proofs.SideBound

/-!
# The groups form a tiling with no spine in any open group
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}

variable {C : Set Cell}

theorem group_count (c : Plan B D M E F L) (ne : M.Nonempty) :
    (blocks F L (good B M E L F)).ncard ≤ 40 * M.ncard := by
  have sub : good B M E L F ⊆ (F : Set Cell) := fun _ hr => hr.1
  have := block_count L sub
  have := chain_bound c ne
  have := set_aside_bound c ne
  omega

theorem grouped_tiling (c : Plan B D M E F L) :
    Grouping B (walls B D E) F (blocks F L (good B M E L F)) := by
  have sub : good B M E L F ⊆ (F : Set Cell) := fun _ hr => hr.1
  obtain ⟨fin,ne,part,disj⟩ := block_partition L sub
  exact area_partition c fin ne part disj (block_connected c sub)

theorem chain_bank (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hi : i ∈ M)
    (hr : R ∈ C) (label : some i.label ∈ labelsOf (L R)) :
    (∀ Q ∈ C, positive i Q) ∨ (∀ Q ∈ C, negative i Q) := by
  let G := good B M E L F
  have sub : G ⊆ (F : Set Cell) := fun _ h => h.1
  have inside : C ⊆ G := by
    obtain ⟨_,_,rfl⟩ := hc
    exact fun _ h => h.1
  have labels := chain_labels c sub (fun _ h => good_two c ne h) hc
  have side (Q) (hq : Q ∈ C) : splitSide i Q := by
    apply tile_spine_side c (sub (inside hq)) hi
    rwa [← labels R hr Q hq]
  let sideOf (Q : Cell) := some i.label ∈ labelsOf (L Q) ∧ positive i Q
  have keep : ∀ Q ∈ G, ∀ T ∈ G, Join L Q T → sideOf Q = sideOf T := by
    intro Q hq T ht j
    have eq := join_labels c hq.1 ht.1 (good_two c ne hq) (good_two c ne ht) j
    by_cases lab : some i.label ∈ labelsOf (L Q)
    · have lab' : some i.label ∈ labelsOf (L T) := eq ▸ lab
      have iff := join_bank c hq.1 ht.1 hi (tile_spine_side c hq.1 hi lab)
        (tile_spine_side c ht.1 hi lab') j hq
      simp [sideOf,lab,lab',iff]
    · simp [sideOf,← eq,lab]
  have same := chain_constant hc sideOf keep R hr
  by_cases pos : positive i R
  · exact Or.inl fun Q hq => (show sideOf Q from (same Q hq) ▸ (show sideOf R from ⟨label,pos⟩)).2
  refine Or.inr fun Q hq => (side Q hq).resolve_left fun a => ?_
  have here : sideOf Q := ⟨by rwa [← labels R hr Q hq],a⟩
  rw [← same Q hq] at here
  exact pos here.2

theorem open_group_clear (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ blocks F L (good B M E L F)) : Disjoint (interior (area C)) (drawing M) := by
  rcases hc with chain | ⟨R,hr,rfl⟩
  · have sub : C ⊆ (F : Set Cell) := by
      obtain ⟨_,_,rfl⟩ := chain
      exact fun _ h => h.1.1
    apply Set.disjoint_left.mpr
    intro p hp hm
    obtain ⟨i,hi,pi⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨R,hr,lab⟩ := spine_present c sub hi pi hp
    exact Set.disjoint_left.mp (side_clear (chain_bank c ne chain hi hr lab)) hp pi
  · refine (singleton_clear ((c.tiles R).mp hr.1)).mono_right ?_
    intro p hp
    obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨i,c.spines.sub hi,hp⟩

end Lax610153Proofs
