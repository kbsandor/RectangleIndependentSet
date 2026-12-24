import Lax610153.RowAccounting
import Lax610153Proofs.RestoreTiling
import Lax610153Proofs.FamilyCaps
import Lax610153Proofs.StripDomain
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Bands Lax610153.CyclicStrip Lax610153.StripFamily Lax610153.Strips
open Lax610153.RowAccounting
open Lax610153.Versions (Record base)

variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}

theorem slot_count {M : Layer s} {k : ℕ} (ready : Ready r M z)
    (cap : ∀ C ∈ M.rings, C.len ≤ k) :
    (slots M).Finite ∧ M.rings.ncard ≤ (slots M).ncard ∧ (slots M).ncard ≤ z*k := by
  let box := M.rings ×ˢ (Finset.range k : Set ℕ)
  have included : slots M ⊆ box :=
    fun p hp => ⟨hp.1, Finset.mem_range.mpr (hp.2.trans_le (cap p.1 hp.1))⟩
  have boxFinite : box.Finite := ready.cycles.finite.prod (Finset.range k).finite_toSet
  have finite := boxFinite.subset included
  refine ⟨finite, ?_, ?_⟩
  · exact Set.ncard_le_ncard_of_injOn (fun C => (C, 0))
      (fun C hC => ⟨hC, (ready.cycles.regular C hC).positive⟩)
      (fun _ _ _ _ eq => congrArg Prod.fst eq) finite
  · calc
      (slots M).ncard ≤ box.ncard := Set.ncard_le_ncard included boxFinite
      _ = M.rings.ncard * k := by
        change (M.rings ×ˢ (Finset.range k : Set ℕ)).ncard = _
        rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
      _ ≤ z * k := Nat.mul_le_mul_right k ready.count

/-- Render every version and charge its path and cyclic rows to a common
bound depending only on the incoming geometry and the strip budget. -/
theorem render_size {M : Fin m → Layer s} (hs : 0 < s) (h : valid r M z) :
    ∃ V, rendered r M V ∧ Lax610153.RowAccounting.size r M V ≤
      rowFactor m ((base s)^m) * (previousSize A + r.D.ncard + z) := by
  let k := (base s)^m
  let budget := previousSize A + r.D.ncard + z
  let perVersion := (k+1)^2 * (24 * (1 + 2*k + 2) + 12) + k
  have renderedVersion (v : Fin m) := restore_tiling r (h.1 v)
    (family_caps hs h v).2.1 (family_caps hs h v).2.2
  choose V tiling lengths rows using renderedVersion
  have panels : A.U.ncard ≤ budget := by
    dsimp only [budget, previousSize]
    omega
  have details : r.D.ncard ≤ budget := by dsimp only [budget]; omega
  have oldCost : z ≤ budget := by dsimp only [budget]; omega
  have localBound (v : Fin m) : (locations (V v)).ncard + (slots (M v)).ncard ≤
      perVersion * budget := by
    have slotsBound : (slots (M v)).ncard ≤ z*k :=
      (slot_count (h.1 v) (family_caps hs h v).2.1).2.2
    calc
      _ ≤ (k+1)^2 * (24 * (z + 2 * (z * k) + 2 * r.D.ncard) + 12 * A.U.ncard) +
          z*k := Nat.add_le_add (rows v) slotsBound
      _ ≤ (k+1)^2 * (24 * (budget + 2 * (budget * k) + 2 * budget) + 12 * budget) +
          budget*k := by gcongr
      _ = perVersion * budget := by dsimp only [perVersion]; ring
  have sumBound : totalRows M V ≤ m * (perVersion * budget) := by
    unfold totalRows
    calc
      _ ≤ ∑ _v : Fin m, perVersion * budget :=
        Finset.sum_le_sum fun v _ => localBound v
      _ = m * (perVersion * budget) := by simp
  refine ⟨V, tiling, ?_⟩
  change previousSize A + r.D.ncard + totalRows M V ≤ (1 + m * perVersion) * budget
  calc
    _ ≤ budget + m * (perVersion * budget) := by
      apply Nat.add_le_add _ sumBound
      exact Nat.le_add_right _ _
    _ = _ := by ring

/-- A rendered family witnesses a budget proportional to its actual number
of rows, while keeping every certified walk. -/
theorem reset_cost {M : Fin m → Layer s} {V : Fin m → Set Strip}
    (hs : 0 < s) (h : valid r M z) (til : rendered r M V) :
    valid r M (2 * totalRows M V) := by
  refine ⟨?_, h.2⟩
  intro v
  have ready := h.1 v
  have stays : ∀ x y, (M v).path x y → x ∈ {x ∈ states r | ¬ onRing (M v).rings x} :=
    fun x y step => ⟨pair_inside r x y (ready.sub x y step), ready.away x y step⟩
  have flip : ∀ x ∈ {x ∈ states r | ¬ onRing (M v).rings x},
      other x ∈ {x ∈ states r | ¬ onRing (M v).rings x} :=
    fun _ hx => ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩
  obtain ⟨F, finite, cost, bands, cover⟩ := strip_domain ready.paired (til v) stays flip
  have rowSum : (locations (V v)).ncard + (slots (M v)).ncard ≤ totalRows M V :=
    Finset.single_le_sum (f := fun w => (locations (V w)).ncard + (slots (M w)).ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have nRings := (slot_count ready (family_caps hs h v).2.1).2.1
  exact ⟨ready.cycles, ready.paired, ready.sub, ready.away, ⟨F, finite, by omega, bands, cover⟩,
    by omega⟩

end Lax610153Proofs
