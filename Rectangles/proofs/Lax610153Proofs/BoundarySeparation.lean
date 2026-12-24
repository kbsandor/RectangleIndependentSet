import Lax610153Proofs.ChildInterval
import Lax610153Proofs.GroupPortsApart
import Lax610153Proofs.ChildTwins

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.Subdivision Lax610153.Children

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}

theorem inherited_side (hc : C ∈ G.U) (hi : i ∈ G.ports C) :
    (∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R) := by
  have bank := (N.til.portData _ (G.parent C hc) i hi.1).2.2.1
  have sub := child_subset hc
  rcases bank with h | h
  · left
    intro R hr p hp
    obtain ⟨Q,hq,hp'⟩ := Set.mem_iUnion₂.mp (sub (Set.mem_iUnion₂.mpr ⟨R,hr,hp⟩))
    exact h Q hq p hp'
  · right
    intro R hr p hp
    obtain ⟨Q,hq,hp'⟩ := Set.mem_iUnion₂.mp (sub (Set.mem_iUnion₂.mpr ⟨R,hr,hp⟩))
    exact h Q hq p hp'

theorem child_separate (G : Lax610153.Children.Family A N)
    (z y : Entry) (hz : z ∈ entries G.U G.ports) (hy : y ∈ entries G.U G.ports)
    (eq : physical z = physical y) (ne : z ≠ y) :
    Disjoint (interior (port z.1 z.2)) (interior (port y.1 y.2)) := by
  classical
  obtain ⟨C,i⟩ := z
  obtain ⟨K,j⟩ := y
  have e : i = j := congrArg Prod.fst eq
  subst j
  have banks : decide (∀ R ∈ C, positive i R) = decide (∀ R ∈ K, positive i R) :=
    congrArg Prod.snd eq
  have diff : C ≠ K := fun e => ne (congrArg (fun Q => (Q,i)) e)
  have b := G.boxes C hz.1
  have b' := G.boxes K hy.1
  refine group_ports_apart b.1 b'.1 b.2.2.1 b'.2.2.1 (G.apart hz.1 hy.1 diff) ?_
  by_cases pos : ∀ R ∈ C, positive i R
  · exact Or.inl ⟨pos,of_decide_eq_true (banks.symm.trans (decide_eq_true pos))⟩
  · have neg : ¬∀ R ∈ K, positive i R :=
      fun p => pos (of_decide_eq_true (banks.trans (decide_eq_true p)))
    exact Or.inr ⟨(inherited_side hz.1 hz.2).resolve_left pos,
      (inherited_side hy.1 hy.2).resolve_left neg⟩

theorem child_base_witness (hc : C ∈ G.U) (hw : w ∈ (G.part C).arms) :
    ∃ i ∈ G.ports C, i.label = w.tip.rod.label ∧ w.tip.rod.bar.level ∈ interior (port C i) ∧
      physical (C,i) = (i,w.tip.high) := by
  obtain ⟨a,b,x,bx,held⟩ := ((G.ready C hc).assigned hw).1
  obtain ⟨i,hi,lab,_,bank⟩ := support_physical N.plan N.til a b bx (G.parent C hc) held
  have h : i ∈ G.ports C := ⟨hi,w,hw,lab⟩
  exact ⟨i,h,lab,(child_ports hc h).1 ⟨w,⟨hw,lab⟩,rfl⟩,(child_bank hc h).trans bank⟩

theorem child_port_count (hc : C ∈ G.U) :
    (G.ports C).Finite ∧ (G.ports C).ncard ≤ 2 := by
  obtain ⟨f,n⟩ := N.til.portCount _ (G.parent _ hc)
  have sub : G.ports C ⊆ N.P (G.host C) := fun _ h => h.1
  exact ⟨f.subset sub,(Set.ncard_le_ncard sub f).trans n⟩

end Lax610153Proofs
