import Lax610153Proofs.ArcBasics
import Lax610153Proofs.ProtectedFamily

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.Detours

private theorem perimeter_in_box {B : Box ℝ} : frontier (boxSet B) ⊆ boxSet B := by
  have closed : IsClosed (boxSet B) := isClosed_Icc.prod isClosed_Icc
  exact closed.frontier_subset

private theorem through_data {n : ℕ} {V : Family n} {Q : Fin n → Box ℝ}
    {j : Fin n} {p q : Point} (hj : j ∈ through V Q p q) :
    j ∈ V ∧ (Set.uIcc p q ∩ boxSet (Q j)).Nonempty ∧
      p ∉ boxSet (Q j) ∧ q ∉ boxSet (Q j) := by
  classical
  exact Finset.mem_filter.mp hj

private theorem shell_interval {B : Box ℝ} {z w : Point}
    (hz : z ∈ boxSet B) (hw : w ∈ boxSet B) :
    Set.uIcc z w ⊆ boxSet B := by
  intro k hk
  rw [Set.uIcc_prod_eq] at hk
  exact ⟨Set.uIcc_subset_Icc hz.1 hw.1 hk.1, Set.uIcc_subset_Icc hz.2 hw.2 hk.2⟩

private theorem passage_support {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ}
    {K : Region} {p q z : Point} (h : protects A Q p q K) (hz : z ∈ K) :
    z ∈ Set.uIcc p q ∨ ∃ j ∈ A, z ∈ boxSet (Q j) := by
  rcases h.1 hz with onLink | onRim
  · exact Or.inl onLink
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp onRim
    obtain ⟨mem, hzj⟩ := Set.mem_iUnion.mp hj
    exact Or.inr ⟨j, mem, perimeter_in_box hzj⟩

/-- The protected arcs on either side of the selected shell can be
joined along its perimeter within the sum of their link budgets. -/
theorem protect_join {n : ℕ} {R : Fin n → Box ℕ} {V D L H : Family n}
    {F K J M : Region} {Q : Fin n → Box ℝ} {i : Fin n} {p q u v : Point} {a b : ℕ}
    (h : ShellFamily R V F Q) (sub : D ⊆ through V Q p q)
    (li : i ∉ L) (ri : i ∉ H) (eq : insert i (L ∪ H) = D)
    (ls : L ⊆ through V Q p u) (rs : H ⊆ through V Q v q)
    (uv : u ∈ boxSet (Q i)) (vv : v ∈ boxSet (Q i))
    (left : ∀ z ∈ Set.uIcc p u, z ∈ boxSet (Q i) → z = u)
    (right : ∀ z ∈ Set.uIcc v q, z ∈ boxSet (Q i) → z = v)
    (sep : ∀ z ∈ Set.uIcc p u, ∀ w ∈ Set.uIcc v q, Set.uIcc u v ⊆ Set.uIcc z w)
    (mk : M ⊆ frontier (boxSet (Q i)))
    (l : protects L Q p u K) (r : protects H Q v q J)
    (aK : arc p u a K) (aJ : arc v q b J) (aM : arc u v 4 M) :
    arc p q (a+4+b) (K ∪ M ∪ J) := by
  have iV : i ∈ V := (through_data (sub (eq ▸ Finset.mem_insert_self i (L ∪ H)))).1
  have leftCross {j : Fin n} (hj : j ∈ L) {w : Point} (hw : w ∈ Set.uIcc v q) :
      w ∉ boxSet (Q j) := by
    intro atW
    obtain ⟨_, ⟨z, hz, atZ⟩, _, uOut⟩ := through_data (ls hj)
    exact uOut (shell_interval atZ atW (sep z hz w hw Set.left_mem_uIcc))
  have rightCross {j : Fin n} (hj : j ∈ H) {z : Point} (hz : z ∈ Set.uIcc p u) :
      z ∉ boxSet (Q j) := by
    intro atZ
    obtain ⟨_, ⟨w, hw, atW⟩, vOut, _⟩ := through_data (rs hj)
    exact vOut (shell_interval atZ atW (sep z hz w hw Set.right_mem_uIcc))
  have leftJoin : ∀ z ∈ K, z ∈ M → z = u := by
    intro z hz hm
    have atI := perimeter_in_box (mk hm)
    rcases passage_support l hz with onLink | ⟨j, hj, atJ⟩
    · exact left z onLink atI
    · have ne : j ≠ i := fun e => li (e ▸ hj)
      exact (Set.disjoint_left.mp
        (h.separate (through_data (ls hj)).1 iV ne) atJ atI).elim
  have rightJoin : ∀ z ∈ M, z ∈ J → z = v := by
    intro z hm hz
    have atI := perimeter_in_box (mk hm)
    rcases passage_support r hz with onLink | ⟨j, hj, atJ⟩
    · exact right z onLink atI
    · have ne : j ≠ i := fun e => ri (e ▸ hj)
      exact (Set.disjoint_left.mp
        (h.separate (through_data (rs hj)).1 iV ne) atJ atI).elim
  have endJoin : ∀ z ∈ K, z ∈ J → z = v := by
    intro z hz hw
    rcases passage_support l hz with onLeft | ⟨j, hj, atJ⟩
    · rcases passage_support r hw with onRight | ⟨k, hk, atK⟩
      · exact (split_link_only uv vv left right sep z onLeft onRight).2
      · exact (rightCross hk onLeft atK).elim
    · rcases passage_support r hw with onRight | ⟨k, hk, atK⟩
      · exact (leftCross hj onRight atJ).elim
      · obtain ⟨kV, ⟨w, onRight, atW⟩, _⟩ := through_data (rs hk)
        have ne : j ≠ k := fun same => leftCross hj onRight (same.symm ▸ atW)
        exact (Set.disjoint_left.mp
          (h.separate (through_data (ls hj)).1 kV ne) atJ atK).elim
  apply arc_join (arc_join aK aM leftJoin) aJ
  intro z hz hr
  exact hz.elim (fun hl => endJoin z hl hr) (fun hm => rightJoin z hm hr)

end Lax610153Proofs
