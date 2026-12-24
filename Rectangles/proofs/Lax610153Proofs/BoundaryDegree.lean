import Lax610153Proofs.CornerGates
import Lax610153Proofs.MarkEdge
import Lax610153Proofs.ChooseGates
import Lax610153Proofs.GateTransition
import Lax610153Proofs.SingleJump
import Lax610153Proofs.ArcSeparation

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime
open scoped Classical

/-- A simple frontier traversal gives a clock and a four-coloring.
Non-near colors have many corner times in both arcs between them,
and the coloring has nonzero circulation on the mosaic. -/
theorem boundary_degree {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {γ : ℝ → Point} (cont : ContinuousOn γ (Set.Icc 0 1))
    (ends : γ 0 = γ 1) (inj : Set.InjOn γ (Set.Ico 0 1))
    (image : γ '' Set.Icc 0 1 = frontier (mosaic f g W))
    (large : 32 ≤ sides (mosaic f g W)) :
    ∃ (t : Point → ℝ) (D : Finset ℝ) (col : Point → Color),
      (∀ p ∈ frontier (mosaic f g W), t p ∈ Set.Ico 0 1 ∧ γ (t p) = p) ∧
      (∀ u, u ∈ D ↔ ∃ z ∈ corners (mosaic f g W), t z.1 = u) ∧
      (∀ p q, ¬ near (col p) (col q) →
        sides (mosaic f g W) ≤ 16 * betweenCount D (t p) (t q) ∧
        sides (mosaic f g W) ≤ 16 * outsideCount D (t p) (t q)) ∧
      circulation W (col ∘ node f g) ≠ 0 := by
  have onTraversal (p : Point) (hp : p ∈ frontier (mosaic f g W)) :
      ∃ a ∈ Set.Ico (0 : ℝ) 1, γ a = p := by
    rw [← image] at hp
    obtain ⟨u,hu,rfl⟩ := hp
    rcases hu.2.lt_or_eq with lt | rfl
    · exact ⟨u,⟨hu.1,lt⟩,rfl⟩
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,ends⟩
  choose! t tRange tValue using onTraversal
  have tInj : Set.InjOn t (frontier (mosaic f g W)) := by
    intro p hp q hq same
    exact (tValue p hp).symm.trans ((congrArg γ same).trans (tValue q hq))
  obtain ⟨D,spec,count,occupied⟩ := corner_times hf hg W t tInj
  obtain ⟨gates,ga,gb,gc,gd,spacing⟩ := choose_gates D (by omega)
  let τ := t ∘ node f g
  let col := band gates ∘ t
  have rim (x : Site) (hx : ∃ y, edge W x y) : node f g x ∈ frontier (mosaic f g W) :=
    (node_on_frontier hf hg W x).mpr hx
  have located (x : Site) (hx : ∃ y, edge W x y) :
      τ x ∈ Set.Ico 0 1 ∧ γ (τ x) = node f g x := ⟨tRange _ (rim x hx),tValue _ (rim x hx)⟩
  have distinct (x y : Site) (hx : ∃ w, edge W x w) (hy : ∃ w, edge W y w)
      (eq : τ x = τ y) : x = y := by
    have same := tInj (rim x hx) (rim y hy) eq
    exact Prod.ext (hf.injective (congrArg Prod.fst same)) (hg.injective (congrArg Prod.snd same))
  have order (x y : Site) (exy : edge W x y) (lt : τ x < τ y) :
      gap (times W τ) (τ x) (τ y) :=
    edge_time_gap hf hg W cont ends inj image τ located exy lt
  obtain ⟨p,q,edgePQ,zero,one,unique⟩ :=
    gate_transition W τ gates distinct order (grid_two W)
      (occupied _ ga) (occupied _ gb) (occupied _ gc) (occupied _ gd)
  refine ⟨t,D,col,fun p hp => ⟨tRange p hp,tValue p hp⟩,spec,?_,?_⟩
  · intro p q apart
    obtain ⟨between,outside⟩ := spacing (t p) (t q) apart
    exact ⟨by omega,by omega⟩
  · exact single_jump W (col ∘ node f g) p q edgePQ zero one unique

end Lax610153Proofs
