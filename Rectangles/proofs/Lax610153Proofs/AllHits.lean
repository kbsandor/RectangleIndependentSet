import Lax610153.StripFamily
import Lax610153Proofs.ActiveHits
import Lax610153Proofs.PartsTest
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges Lax610153.Transfer
open Lax610153.Subdivision Lax610153.Predecessor Lax610153.PositionTests Lax610153.Refinement
open Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Versions (Record)

/-- Count row and test intersections across all predecessor cycles. The common
test partition is charged once, since no two rows share a panel position. -/
theorem all_hits {B : Cell} {A : Source B} {N : Layout B}
    {G : Lax610153.Children.Family A N} {J : Link → Set ℝ} {V : Ranges}
    {partition : Set Cell → Set (Set ℝ)} {m s k : ℕ}
    (r : Record A m s) (R : Set (Cycle s)) (rings : Rings r R)
    (cap : ∀ C ∈ R, C.len ≤ k) (t : TestPartition G J r.R V partition) :
    (∑ C ∈ rings.finite.toFinset, (strip_hits C A.U partition).ncard) ≤
      R.ncard * k + (12 * (links G).ncard + 3 * A.U.ncard) := by
  classical
  let S := {p : Cycle s × ℕ | p.1 ∈ R ∧ p.2 < p.1.len}
  let box := R ×ˢ (Finset.range k : Set ℕ)
  have included : S ⊆ box :=
    fun p hp => ⟨hp.1, Finset.mem_range.mpr (hp.2.trans_le (cap p.1 hp.1))⟩
  have boxFinite : box.Finite := rings.finite.prod (Finset.range k).finite_toSet
  have countRows : S.ncard ≤ R.ncard * k := by
    calc
      S.ncard ≤ box.ncard := Set.ncard_le_ncard included boxFinite
      _ = R.ncard * k := by
        change (R ×ˢ (Finset.range k : Set ℕ)).ncard = _
        rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
  let row (p : Cycle s × ℕ) := p.1.row p.2 '' p.1.base
  have bands : ∀ p ∈ S, Band (row p) := by
    intro p hp
    have reg := rings.regular p.1 hp.1
    have m := reg.maps p.2 hp.2
    obtain ⟨clock, law, read⟩ := m.read
    exact band_image reg.band m.fixed law read
  have apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ row i, ∀ y ∈ row j, x.1 = y.1 → i = j := by
    rintro ⟨C, i⟩ hi ⟨D, j⟩ hj _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ eq
    have same := rings.apart C hi.1 D hj.1 (C.row i x)
      ⟨x, hx, i, hi.2, rfl⟩ ⟨y, hy, j, hj.2, eq.symm⟩
    subst D
    exact Prod.ext rfl ((rings.regular C hi.1).unique i hi.2 j hj.2 x hx y hy eq).1
  let hits := {p : (Cycle s × ℕ) × Set Cell × Set ℝ | p.1 ∈ S ∧ p.2.1 ∈ A.U ∧
    p.2.2 ∈ partition p.2.1 ∧ ∃ x ∈ row p.1, x.1.1 = p.2.1 ∧ time x ∈ p.2.2}
  obtain ⟨hitsFinite, hitsBound⟩ : hits.Finite ∧
      hits.ncard ≤ S.ncard + (12 * (links G).ncard + 3 * A.U.ncard) :=
    active_hits t S (boxFinite.subset included) row bands apart
  have finiteFiber (C : Cycle s) : (strip_hits C A.U partition).Finite :=
    (Set.finite_univ.prod t.finite).subset
      (fun p hp => ⟨Set.mem_univ p.1, hp.1, hp.2.1⟩)
  let fibers (C : Cycle s) := (finiteFiber C).toFinset
  let pieces := rings.finite.toFinset.sigma fibers
  let encode (p : Σ C : Cycle s, Fin C.len × Set Cell × Set ℝ) :
      (Cycle s × ℕ) × Set Cell × Set ℝ := ((p.1, p.2.1), p.2.2)
  have encInj : Function.Injective encode := by
    rintro ⟨C, i, a⟩ ⟨D, j, b⟩ eq
    change ((C, i.val), a) = ((D, j.val), b) at eq
    have sameC : C = D := congrArg (fun p : (Cycle s × ℕ) × Set Cell × Set ℝ => p.1.1) eq
    subst D
    have sameIndex : i = j := Fin.ext
      (congrArg (fun p : (Cycle s × ℕ) × Set Cell × Set ℝ => p.1.2) eq)
    have sameTest : a = b := congrArg Prod.snd eq
    subst j
    subst b
    rfl
  have lands : Set.MapsTo encode (pieces : Set _) hits := by
    rintro ⟨C, i, a⟩ hp
    obtain ⟨hC, hhit⟩ := Finset.mem_sigma.mp hp
    obtain ⟨panel, test, x, hx, eq, ht⟩ := (finiteFiber C).mem_toFinset.mp hhit
    exact ⟨⟨rings.finite.mem_toFinset.mp hC, i.isLt⟩, panel, test, C.row i x,
      ⟨x, hx, rfl⟩, eq, ht⟩
  calc
    (∑ C ∈ rings.finite.toFinset, (strip_hits C A.U partition).ncard) =
        (pieces : Set _).ncard := by
      simp only [pieces, Set.ncard_coe_finset, Finset.card_sigma, fibers, ← Set.ncard_eq_toFinset_card]
    _ ≤ hits.ncard := Set.ncard_le_ncard_of_injOn encode (fun p hp => lands hp) encInj.injOn hitsFinite
    _ ≤ S.ncard + (12 * (links G).ncard + 3 * A.U.ncard) := hitsBound
    _ ≤ R.ncard * k + (12 * (links G).ncard + 3 * A.U.ncard) := Nat.add_le_add_right countRows _

end Lax610153Proofs
