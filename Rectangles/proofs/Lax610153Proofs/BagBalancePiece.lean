import Lax610153Proofs.RegularClip
import Lax610153Proofs.ReflexOrigin
import Lax610153Proofs.CornerSupport

/-!
# Inherited corners of a clipped group piece
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open scoped Classical

private theorem no_reflex_interior {A : Region} {p : Point}
    (inside : p ∈ interior A) : ¬ reflexAt A p := by
  rintro ⟨r, u, absent, _⟩
  obtain ⟨δ, positive, around⟩ := Metric.isOpen_iff.mp isOpen_interior p inside
  apply absent
  refine ⟨δ, positive, fun x hx y hy => interior_subset (around ?_)⟩
  rw [← ball_prod_same p.1 p.2, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  constructor
  · cases r <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] <;>
      exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  · cases u <;> simp only [offset, Bool.false_eq_true, if_false, if_true, Set.mem_Ioo] <;>
      exact ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩

/-- A clipped entry inherits reflex points either from the new slab or
from marked earlier corners strictly inside that slab. -/
theorem group_piece {B : Box ℝ} {P Q R T : Region} {k G : ℕ} {old : Finset Point}
    (_hk : 1 ≤ k) (room : 8*k^2 ≤ G)
    (_regP : IsRegion P) (_regQ : IsRegion Q) (regR : IsRegion R) (regT : IsRegion T)
    (frame : T ⊆ boxSet B) (sub : T ⊆ Q)
    (bdT : sides T ≤ 8*k^2) (bdR : sides R ≤ 10*G)
    (inh : ∀ p, reflexAt R p → reflexAt P p ∨ reflexAt Q p)
    (prior : ∀ p ∈ interior (boxSet B), reflexAt P p → p ∈ old)
    (limit : (old.filter (· ∈ interior T)).card ≤ G) :
    let D := closure (interior (R ∩ T))
    IsRegion D ∧ sides D ≤ 512*G^2 ∧ {p | reflexAt D p}.ncard ≤ 2*G ∧
      ∀ p, reflexAt D p → p ∈ old ∨ (p,false) ∈ corners T := by
  intro D
  let input : Finset Bool := {false,true}
  let part (b : Bool) := if b then T else R
  have reg (b : Bool) (_ : b ∈ input) : IsRegion (part b) := by
    cases b
    · exact regR
    · exact regT
  have actual : (⋂ b ∈ input, part b) = R ∩ T := by
    ext p
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hall
      exact ⟨hall false (by simp [input]), hall true (by simp [input])⟩
    · intro h b _
      cases b
      · exact h.1
      · exact h.2
  have source (p : Point) (corner : reflexAt D p) :
      p ∈ old.filter (· ∈ interior T) ∨ (p,false) ∈ corners T := by
    by_cases same : reflexAt T p
    · exact Or.inr (reflexAt_corner same)
    have atClip : reflexAt (closure (interior (⋂ b ∈ input, part b))) p := by
      rw [actual]
      exact corner
    obtain ⟨inAll, someReflex⟩ := region_reflex_regular_intersection input part reg atClip
    have insideT : p ∈ interior T :=
      (inAll true (by simp [input])).resolve_right same
    obtain ⟨b, _, fromInput⟩ := someReflex
    have fromR : reflexAt R p := by
      cases b
      · exact fromInput
      · exact (same fromInput).elim
    have fromP := (inh p fromR).resolve_right (no_reflex_interior (interior_mono sub insideT))
    exact Or.inl (Finset.mem_filter.mpr ⟨prior p (interior_mono frame insideT) fromP, insideT⟩)
  have bdTG : sides T ≤ G := bdT.trans room
  have width : sides D ≤ 512*G^2 := by
    calc
      _ ≤ 2*(sides R + sides T)^2 := clip_sides regR regT
      _ ≤ 2*(10*G+G)^2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add bdR bdTG) _)
      _ = 242*G^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  let marks := old.filter (· ∈ interior T)
  let turn (p : Point) := (p,false)
  have unique : Function.Injective turn := fun _ _ h => congrArg Prod.fst h
  have covered : turn '' {p | reflexAt D p} ⊆ corners T ∪ turn '' (marks : Set Point) := by
    rintro _ ⟨p, hp, rfl⟩
    rcases source p hp with hit | hit
    · exact Or.inr (Set.mem_image_of_mem _ hit)
    · exact Or.inl hit
  refine ⟨clip_region regR regT, width, ?_, ?_⟩
  · calc
      _ = (turn '' {p | reflexAt D p}).ncard := (unique.injOn.ncard_image).symm
      _ ≤ (corners T ∪ turn '' (marks : Set Point)).ncard :=
        Set.ncard_le_ncard covered ((corners_finite regT).union (marks.finite_toSet.image _))
      _ ≤ sides T + (turn '' (marks : Set Point)).ncard := Set.ncard_union_le _ _
      _ = sides T + marks.card := by rw [unique.injOn.ncard_image, Set.ncard_coe_finset]
      _ ≤ 2*G := by
        have price : marks.card ≤ G := limit
        omega
  · intro p hp
    exact (source p hp).imp (fun hit => (Finset.mem_filter.mp hit).1) id

end Lax610153Proofs
