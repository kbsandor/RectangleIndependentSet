import Lax610153.Transfer
import Lax610153Proofs.MixedResults
import Mathlib.Data.Set.Card.Arithmetic

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Banks Lax610153.Ports
open Lax610153.PanelLemma Lax610153.Transfer Lax610153.Extensions

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}

theorem entries_bound (til : PanelTiling B D M E F U P) :
    (entries U P).Finite ∧ (entries U P).ncard ≤ 2 * U.ncard := by
  classical
  let fibers (C : Set Cell) : Set Entry := (fun i => (C, i)) '' P C
  have grouped : entries U P = ⋃ C ∈ U, fibers C := by
    ext ⟨C, i⟩
    simp [entries, fibers, and_comm]
  have sizes (C : Set Cell) : (fibers C).ncard = (P C).ncard :=
    Set.ncard_image_of_injective (P C) (fun _ _ h => congrArg Prod.snd h)
  have finite := til.tiling.finite
  rw [grouped]
  refine ⟨finite.biUnion (fun C hC => (til.portCount C hC).1.image _), ?_⟩
  calc
    _ ≤ ∑ C ∈ finite.toFinset, (fibers C).ncard := by
      simpa only [finite.mem_toFinset] using finite.toFinset.set_ncard_biUnion_le fibers
    _ ≤ ∑ C ∈ finite.toFinset, 2 := by
      apply Finset.sum_le_sum
      intro C hC
      rw [sizes]
      exact (til.portCount C (finite.mem_toFinset.mp hC)).2
    _ = 2 * U.ncard := by
      simp [Set.ncard_eq_toFinset_card U finite, Nat.mul_comm]

theorem entries_apart (til : PanelTiling B D M E F U P) (z w : Entry)
    (hz : z ∈ entries U P) (hw : w ∈ entries U P) (key : physical z = physical w) (ne : z ≠ w) :
    Disjoint (interior (port z.1 z.2)) (interior (port w.1 w.2)) := by
  classical
  obtain ⟨C, i⟩ := z
  obtain ⟨K, j⟩ := w
  have rod_eq : i = j := congrArg Prod.fst key
  subst j
  have panel_ne : C ≠ K := fun eq => ne (congrArg (fun S : Set Cell => (S, i)) eq)
  have side_eq : decide (∀ R ∈ C, positive i R) = decide (∀ R ∈ K, positive i R) :=
    congrArg Prod.snd key
  apply til.separate C hz.1 K hw.1 panel_ne i hz.2 hw.2
  by_cases pos : ∀ R ∈ C, positive i R
  · have other_pos := of_decide_eq_true (side_eq.symm.trans (decide_eq_true pos))
    exact Or.inl ⟨pos, other_pos⟩
  · have other_not_pos : ¬ ∀ R ∈ K, positive i R := fun h =>
      pos (of_decide_eq_true (side_eq.trans (decide_eq_true h)))
    exact Or.inr ⟨((til.portData C hz.1 i hz.2).2.2.1).resolve_left pos,
      ((til.portData K hw.1 i hw.2).2.2.1).resolve_left other_not_pos⟩

end Lax610153Proofs
