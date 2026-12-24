import Lax610153Proofs.SeparatorCost
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Union

namespace Lax610153Proofs

open Lax610153.SeparatorTree Finset

variable {α : Type} [DecidableEq α]

/-- The local induced-subgraph separator required by the recursion. -/
structure BalancedCut (G : SimpleGraph α) (C : ℝ) (V : Finset α) where
  removed : Finset α
  left : Finset α
  right : Finset α
  cover : removed ∪ left ∪ right = V
  removedLeft : Disjoint removed left
  removedRight : Disjoint removed right
  sides : Disjoint left right
  leftSmall : 3*left.card ≤ 2*V.card
  rightSmall : 3*right.card ≤ 2*V.card
  cost : (removed.card : ℝ) ≤ C * √(V.card : ℝ)
  noCross : ∀ ⦃x y⦄, x ∈ left → y ∈ right → ¬G.Adj x y

private structure Assignment (G : SimpleGraph α) (r : ℕ) (V : Finset α) where
  removed : Finset α
  within : removed ⊆ V
  group : α → Finset α
  covers : ∀ ⦃x⦄, x ∈ V \ removed → x ∈ group x
  contained : ∀ ⦃x⦄, x ∈ V \ removed → group x ⊆ V \ removed
  small : ∀ ⦃x⦄, x ∈ V \ removed → (group x).card ≤ r
  same : ∀ ⦃x y⦄, x ∈ V \ removed → y ∈ group x → group x = group y
  edges : ∀ ⦃x y⦄, x ∈ V \ removed → y ∈ V \ removed → G.Adj x y → group x = group y

private theorem build_assignment {G : SimpleGraph α} {C : ℝ} {r : ℕ}
    (cut : ∀ V : Finset α, r < V.card → Nonempty (BalancedCut G C V)) (V : Finset α) :
    ∃ a : Assignment G r V, Recursion r C V.card a.removed.card := by
  by_cases base : V.card ≤ r
  · let a : Assignment G r V := {
      removed := ∅
      within := empty_subset _
      group := fun _ => V
      covers := by intro x h; exact (mem_sdiff.mp h).1
      contained := by simp
      small := by intro x hx; exact base
      same := by intros; rfl
      edges := by intros; rfl }
    exact ⟨a, Recursion.small base⟩
  · have large : r < V.card := Nat.lt_of_not_ge base
    obtain ⟨b⟩ := cut V large
    obtain ⟨aL,tL⟩ := build_assignment cut b.left
    obtain ⟨aR,tR⟩ := build_assignment cut b.right
    have lV : b.left ⊆ V := by
      intro x hx
      rw [← b.cover]
      exact mem_union_left _ (mem_union_right _ hx)
    have rV : b.right ⊆ V := by
      intro x hx
      rw [← b.cover]
      exact mem_union_right _ hx
    have dV : b.removed ⊆ V := by
      intro x hx
      rw [← b.cover]
      exact mem_union_left _ (mem_union_left _ hx)
    let removed := b.removed ∪ aL.removed ∪ aR.removed
    let group x := if x ∈ b.left then aL.group x else aR.group x
    have intoLeft {x : α} (hx : x ∈ b.left \ aL.removed) : group x = aL.group x :=
      if_pos (mem_sdiff.mp hx).1
    have intoRight {x : α} (hx : x ∈ b.right \ aR.removed) : group x = aR.group x :=
      if_neg (disjoint_left.mp b.sides.symm (mem_sdiff.mp hx).1)
    have fromLeft : b.left \ aL.removed ⊆ V \ removed := by
      intro x hx
      obtain ⟨left,safe⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨lV left, ?_⟩
      simp only [removed, mem_union, not_or]
      exact ⟨⟨disjoint_left.mp b.removedLeft.symm left,safe⟩,
        fun h => disjoint_left.mp b.sides left (aR.within h)⟩
    have fromRight : b.right \ aR.removed ⊆ V \ removed := by
      intro x hx
      obtain ⟨right,safe⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨rV right, ?_⟩
      simp only [removed, mem_union, not_or]
      exact ⟨⟨disjoint_left.mp b.removedRight.symm right,
        fun h => disjoint_left.mp b.sides.symm right (aL.within h)⟩,safe⟩
    have split {x : α} (hx : x ∈ V \ removed) :
        x ∈ b.left \ aL.removed ∨ x ∈ b.right \ aR.removed := by
      obtain ⟨inV, notRemoved⟩ := mem_sdiff.mp hx
      have inCover : x ∈ b.removed ∪ b.left ∪ b.right := b.cover.symm ▸ inV
      simp only [removed, mem_union, not_or] at notRemoved
      rcases mem_union.mp inCover with old | right
      · rcases mem_union.mp old with bad | left
        · exact (notRemoved.1.1 bad).elim
        · exact Or.inl (mem_sdiff.mpr ⟨left,notRemoved.1.2⟩)
      · exact Or.inr (mem_sdiff.mpr ⟨right,notRemoved.2⟩)
    let joined : Assignment G r V := {
      removed := removed
      within := union_subset (union_subset dV (aL.within.trans lV)) (aR.within.trans rV)
      group := group
      covers := by
        intro x hx
        rcases split hx with left | right
        · rw [intoLeft left]
          exact aL.covers left
        · rw [intoRight right]
          exact aR.covers right
      contained := by
        intro x hx
        rcases split hx with left | right
        · rw [intoLeft left]
          exact (aL.contained left).trans fromLeft
        · rw [intoRight right]
          exact (aR.contained right).trans fromRight
      small := by
        intro x hx
        rcases split hx with left | right
        · rw [intoLeft left]
          exact aL.small left
        · rw [intoRight right]
          exact aR.small right
      same := by
        intro x y hx hy
        rcases split hx with left | right
        · rw [intoLeft left] at hy
          rw [intoLeft left,intoLeft (aL.contained left hy)]
          exact aL.same left hy
        · rw [intoRight right] at hy
          rw [intoRight right,intoRight (aR.contained right hy)]
          exact aR.same right hy
      edges := by
        intro x y hx hy edge
        rcases split hx with xL | xR <;> rcases split hy with yL | yR
        · rw [intoLeft xL,intoLeft yL]
          exact aL.edges xL yL edge
        · exact (b.noCross (mem_sdiff.mp xL).1 (mem_sdiff.mp yR).1 edge).elim
        · exact (b.noCross (mem_sdiff.mp yL).1 (mem_sdiff.mp xR).1 edge.symm).elim
        · rw [intoRight xR,intoRight yR]
          exact aR.edges xR yR edge }
    have removedCount : removed.card = b.removed.card + (aL.removed.card + aR.removed.card) := by
      have dL : Disjoint b.removed aL.removed :=
        disjoint_of_subset_right aL.within b.removedLeft
      have dR : Disjoint (b.removed ∪ aL.removed) aR.removed :=
        disjoint_union_left.mpr
          ⟨disjoint_of_subset_right aR.within b.removedRight, b.sides.mono aL.within aR.within⟩
      change (b.removed ∪ aL.removed ∪ aR.removed).card = _
      rw [card_union_of_disjoint dR,card_union_of_disjoint dL,Nat.add_assoc]
    have mass : b.left.card + b.right.card ≤ V.card := by
      have both : Disjoint (b.removed ∪ b.left) b.right :=
        disjoint_union_left.mpr ⟨b.removedRight,b.sides⟩
      have all := congrArg Finset.card b.cover
      rw [card_union_of_disjoint both,card_union_of_disjoint b.removedLeft] at all
      omega
    refine ⟨joined, ?_⟩
    change Recursion r C V.card removed.card
    rw [removedCount]
    exact Recursion.split [(b.left.card,aL.removed.card),(b.right.card,aR.removed.card)]
      large b.cost (by simp [b.leftSmall,b.rightSmall]) (by simpa using mass)
      (by simp [tL,tR])
termination_by V.card
decreasing_by
  · have := b.leftSmall
    omega
  · have := b.rightSmall
    omega

/-- Given a separator for every large induced subgraph, remove linearly many
vertices in the separator scale and partition the survivors into small groups. -/
theorem separator_groups {G : SimpleGraph α} {C : ℝ} {r : ℕ} (cutoff : 1 ≤ r)
    (nonneg : 0 ≤ C)
    (cut : ∀ V : Finset α, r < V.card → Nonempty (BalancedCut G C V))
    (V : Finset α) :
    ∃ D ⊆ V, ∃ groups : Finset (Finset α),
      (D.card : ℝ) ≤ 6*C*(V.card : ℝ)/√(r : ℝ) ∧
      groups.biUnion id = V \ D ∧
      (∀ X ∈ groups, X.Nonempty ∧ X.card ≤ r) ∧
      ∀ X ∈ groups, ∀ Y ∈ groups, X ≠ Y →
        Disjoint X Y ∧ ∀ x ∈ X, ∀ y ∈ Y, ¬G.Adj x y := by
  obtain ⟨a, rec⟩ := build_assignment cut V
  let groups := (V \ a.removed).image a.group
  refine ⟨a.removed,a.within,groups,separator_cost cutoff nonneg rec, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨X,source,hx⟩ := mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp source
      exact a.contained hy hx
    · intro hx
      exact mem_biUnion.mpr ⟨a.group x,mem_image.mpr ⟨x,hx,rfl⟩,a.covers hx⟩
  · intro X hX
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    exact ⟨⟨x,a.covers hx⟩,a.small hx⟩
  · intro X hX Y hY different
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    refine ⟨disjoint_left.mpr ?_, ?_⟩
    · intro z zx zy
      exact different ((a.same hx zx).trans (a.same hy zy).symm)
    · intro u hu v hv edge
      exact different ((a.same hx hu).trans
        ((a.edges (a.contained hx hu) (a.contained hy hv) edge).trans (a.same hy hv).symm))

end Lax610153Proofs
