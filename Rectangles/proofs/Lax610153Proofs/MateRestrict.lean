import Lax610153.Strips
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs.MateRestrict

open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Strips

/-- Keep the edges whose source was not set aside. On complete strips
the two endpoints are removed together. -/
def keep (P : System) (L : Set Tick) : System := fun x y => P x y ∧ x ∉ L

private theorem same_position {x y : Tick} (pos : x.1 = y.1) :
    x = y ∨ x = other y := by
  by_cases bit : x.2 = y.2
  · exact Or.inl (Prod.ext pos bit)
  · right
    refine Prod.ext pos ?_
    change x.2 = !y.2
    cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy] at bit ⊢

/-- Every actual edge is a forward row transition of one complete
strip, possibly read in reverse. -/
theorem edge_of_tiling {P : System} {D : Set Tick} {W : Set Strip}
    (til : Tiling D P W) (pair : Paired P)
    (dom : ∀ x y, P x y → x ∈ D) {x y : Tick} (edge : P x y) :
    ∃ u ∈ W, ∃ t ∈ u.start, ∃ i < u.len,
      (x = u.route t i ∧ y = other (u.route t (i+1))) ∨
        (y = u.route t i ∧ x = other (u.route t (i+1))) := by
  obtain ⟨⟨u,i⟩,⟨⟨hu,hi⟩,t,ht,pos⟩,_⟩ := til.rows x (dom x y edge)
  have run := (til.valid u hu).trace t ht
  rcases same_position pos.symm with facing | backward
  · have before : i < u.len := by
      by_contra! beyond
      have last : i = u.len := le_antisymm hi beyond
      exact run.2.2 y ((facing.trans (congrArg (u.route t) last)) ▸ edge)
    have step := run.1 i before
    have endEq : y = other (u.route t (i+1)) :=
      pair.matching.1 _ _ _ edge (facing.symm ▸ step)
    exact ⟨u,hu,t,ht,i,before,Or.inl ⟨facing,endEq⟩⟩
  · cases i with
    | zero => exact (run.2.1 y (backward ▸ edge)).elim
    | succ i =>
      have before : i < u.len := hi
      have step := pair.reverse _ _ (run.1 i before)
      have endEq : y = u.route t i :=
        pair.matching.1 _ _ _ edge (backward.symm ▸ step)
      exact ⟨u,hu,t,ht,i,before,Or.inr ⟨endEq,backward⟩⟩

/-- If the deleted domain is constant over each strip and closed
under switching copies, restrict to the unremoved whole strips. -/
theorem restrict_tiling {P : System} {D L : Set Tick} {W : Set Strip}
    (til : Tiling D P W) (pair : Paired P) (dom : ∀ x y, P x y → x ∈ D)
    (flipL : ∀ a, other a ∈ L ↔ a ∈ L)
    (uniform : ∀ u ∈ W, ∀ x ∈ u.start, ∀ y ∈ u.start, ∀ i ≤ u.len, ∀ j ≤ u.len,
      u.route x i ∈ L ↔ u.route y j ∈ L) :
    Paired (keep P L) ∧ ∃ W', W' ⊆ W ∧ Tiling (D \ L) (keep P L) W' := by
  have both {x y : Tick} (edge : P x y) : x ∈ L ↔ y ∈ L := by
    obtain ⟨u,hu,t,ht,i,hi,directions⟩ := edge_of_tiling til pair dom edge
    have next := (uniform u hu t ht t ht i hi.le (i+1) hi).trans
      (flipL (u.route t (i+1))).symm
    rcases directions with ⟨left,right⟩ | ⟨left,right⟩
    · rw [left,right]
      exact next
    · rw [left,right]
      exact next.symm
  have pairedKeep : Paired (keep P L) := by
    refine ⟨?_,⟨?_,?_⟩,?_⟩
    · intro x y edge
      exact ⟨pair.reverse _ _ edge.1, fun hit => edge.2 ((both edge.1).mpr hit)⟩
    · exact fun _ _ _ a b => pair.matching.1 _ _ _ a.1 b.1
    · exact fun _ _ _ a b => pair.matching.2 _ _ _ a.1 b.1
    · exact fun x h => pair.different x h.1
  let W' := {u ∈ W | ∀ x ∈ u.start, u.route x 0 ∉ L}
  have sub : W' ⊆ W := fun _ h => h.1
  have clean {u : Strip} (hu : u ∈ W') {x : Tick} (hx : x ∈ u.start)
      {i : ℕ} (hi : i ≤ u.len) : u.route x i ∉ L :=
    fun hit => hu.2 x hx ((uniform u hu.1 x hx x hx i hi 0 (Nat.zero_le _)).mp hit)
  refine ⟨pairedKeep,W',sub,⟨til.finite.subset sub,?_,?_,?_,?_⟩⟩
  · intro u hu
    have path := til.valid u hu.1
    refine ⟨path.beginAt,?_,path.orient,path.interval,path.transport⟩
    intro x hx
    have completeP := path.trace x hx
    exact ⟨fun i hi => ⟨completeP.1 i hi,clean hu hx hi.le⟩,
      fun y edge => completeP.2.1 y edge.1,
      fun y edge => completeP.2.2 y edge.1⟩
  · rintro u hu i hi z ⟨x,hx,rfl⟩
    exact ⟨til.inside u hu.1 i hi ⟨x,hx,rfl⟩,clean hu hx hi⟩
  · intro z hz
    obtain ⟨⟨u,i⟩,⟨⟨hu,hi⟩,t,ht,pos⟩,unique⟩ := til.rows z hz.1
    have live : u.route t i ∉ L := by
      intro hit
      rcases same_position pos with front | back
      · exact hz.2 (front ▸ hit)
      · exact hz.2 ((flipL z).mp (back ▸ hit))
    have retained : u ∈ W' :=
      ⟨hu, fun x hx hit => live ((uniform u hu x hx t ht 0 (Nat.zero_le _) i hi).mp hit)⟩
    refine ⟨(u,i),⟨⟨retained,hi⟩,t,ht,pos⟩,?_⟩
    rintro ⟨v,j⟩ ⟨⟨hv,hj⟩,here⟩
    exact unique (v,j) ⟨⟨hv.1,hj⟩,here⟩
  · exact til.countable.subset (fun _ h => ⟨h.1.1,h.2⟩)

end Lax610153Proofs.MateRestrict
