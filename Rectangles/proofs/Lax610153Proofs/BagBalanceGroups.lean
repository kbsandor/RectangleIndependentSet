import Lax610153Proofs.SeparatorGroups
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Lax610153Proofs

open Finset SimpleGraph
open scoped Classical

/-- Keep the connected components after removing the separator vertices,
and add each removed vertex as a singleton group. -/
theorem connected_separator_groups {α : Type} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {r : ℕ} (cutoff : 1 ≤ r)
    (cut : ∀ V : Finset α, r < V.card → Nonempty (BalancedCut G 8 V)) :
    ∃ D : Finset α, ∃ groups : Finset (Finset α),
      (D.card : ℝ) ≤ 48 * ((Finset.univ : Finset α).card : ℝ) / √(r : ℝ) ∧
      groups.biUnion id = Finset.univ ∧
      (groups : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ A ∈ groups, A.Nonempty ∧ A.card ≤ r ∧ (G.induce (A : Set α)).Connected ∧
        ∀ ⦃a b⦄, a ∈ A → b ∉ A → G.Adj a b → a ∈ D ∨ b ∈ D) ∧
      groups.card ≤ (Finset.univ : Finset α).card := by
  classical
  obtain ⟨D, _, packed, cost, packedCover, small, separated⟩ :=
    separator_groups cutoff (by norm_num : 0 ≤ (8 : ℝ)) cut (univ : Finset α)
  let H : SimpleGraph α := {
    Adj := fun a b => a ∉ D ∧ b ∉ D ∧ G.Adj a b
    symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  let group (x : α) := (H.connectedComponentMk x).supp.toFinset
  let groups := univ.image group
  have member {x y : α} : y ∈ group x ↔ H.Reachable x y := by
    simp only [group, Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨Reachable.symm, Reachable.symm⟩
  have packedMember {x : α} (hx : x ∉ D) : ∃ A ∈ packed, x ∈ A := by
    apply mem_biUnion.mp
    change x ∈ packed.biUnion id
    rw [packedCover]
    exact mem_sdiff.mpr ⟨mem_univ _, hx⟩
  have stays {A : Finset α} (hA : A ∈ packed) {x y : α}
      (hx : x ∈ A) (hxy : H.Reachable x y) : y ∈ A := by
    have walk := (H.reachable_iff_reflTransGen x y).mp hxy
    clear hxy
    induction walk with
    | refl => exact hx
    | @tail u v _ edge ih =>
      have edgeData : u ∉ D ∧ v ∉ D ∧ G.Adj u v := edge
      obtain ⟨B, hB, vB⟩ := packedMember edgeData.2.1
      by_cases same : A = B
      · exact same ▸ vB
      · exact ((separated A hA B hB same).2 u ih v vB edgeData.2.2).elim
  have groupSmall (x : α) : (group x).card ≤ r := by
    by_cases removed : x ∈ D
    · have sub : group x ⊆ {x} := by
        intro y hy
        have walk := (H.reachable_iff_reflTransGen x y).mp (member.mp hy)
        clear hy
        induction walk with
        | refl => exact mem_singleton_self x
        | @tail u v _ edge ih =>
          have xu : u = x := mem_singleton.mp ih
          have outside : u ∉ D := edge.1
          exact (outside (xu.symm ▸ removed)).elim
      exact (card_le_card sub).trans (by simpa using cutoff)
    · obtain ⟨A, hA, xA⟩ := packedMember removed
      exact (card_le_card (s := group x) (t := A)
        (fun _ hy => stays hA xA (member.mp hy))).trans (small A hA).2
  have groupConn (x : α) : (G.induce (group x : Set α)).Connected := by
    rw [show (group x : Set α) = (H.connectedComponentMk x).supp by simp [group]]
    exact (H.connectedComponentMk x).connected_toSimpleGraph.mono (by
      intro _ _ h
      exact h.2.2)
  refine ⟨D, groups, by norm_num at cost ⊢; exact cost, ?_, ?_, ?_, card_image_le⟩
  · ext x
    exact ⟨fun _ => mem_univ _, fun _ =>
      mem_biUnion.mpr ⟨group x, mem_image.mpr ⟨x, mem_univ _, rfl⟩,
        member.mpr Reachable.rfl⟩⟩
  · intro A hA B hB different
    obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    apply Finset.disjoint_left.mpr
    intro z zx zy
    have reach := (member.mp zx).trans (member.mp zy).symm
    exact different (congrArg (fun C : H.ConnectedComponent => C.supp.toFinset)
      (ConnectedComponent.sound reach))
  · intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    refine ⟨⟨x, member.mpr Reachable.rfl⟩, groupSmall x, groupConn x, ?_⟩
    intro a b ha hb adj
    by_contra! outside
    have edge : H.Adj a b := ⟨outside.1, outside.2, adj⟩
    exact hb (member.mpr ((member.mp ha).trans edge.reachable))

end Lax610153Proofs
