import Lax610153.Bands
import Lax610153Proofs.OpenAtoms
import Lax610153Proofs.AxisCount

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.Walks Lax610153.Groups Lax610153.TimeRanges
open Lax610153.Versions Lax610153.Predecessor Lax610153.Orientation

private def slotBand (C : Set Cell) (b : Bool) (J : Set ℝ) : Set Tick :=
  {x | x.1.1 = C ∧ x.2 = b ∧ time x ∈ J}

private theorem slotBand_band {C : Set Cell} {b : Bool} {J : Set ℝ}
    (ne : J.Nonempty) (order : J.OrdConnected) : Band (slotBand C b J) := by
  obtain ⟨t, ht⟩ := ne
  refine ⟨⟨((C, t), b), rfl, rfl, ht⟩, ?_, ?_⟩
  · intro x hx y hy
    exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
  · intro x hx y hy z eq xz zy
    exact ⟨eq.1.symm.trans hx.1, eq.2.symm.trans hx.2.1,
      order.out hx.2.2 hy.2.2 ⟨xz, zy⟩⟩

/-- Partition the two outgoing time copies on each panel so that every
indexed test on that panel has constant membership within a band. -/
theorem test_bands {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {α : Type} (F : Set α) (fin : F.Finite) (panel : α → Set Cell) (W : α → Set ℝ)
    (spans : ∀ e ∈ F, (W e).Nonempty ∧ (W e).OrdConnected ∧
      W e ⊆ Set.Icc (r.R.lo (panel e)) (r.R.hi (panel e))) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24 * F.ncard + 6 * A.U.ncard ∧
      ∀ I ∈ G, ∀ x ∈ I, ∀ y ∈ I, ∀ e ∈ F, x.1.1 = panel e →
        (time x ∈ W e ↔ time y ∈ W e) := by
  classical
  have panelAtoms (C : Set Cell) (hc : C ∈ A.U) :
      ∃ I : Set (Set ℝ), I.Finite ∧ I.ncard ≤ 12 * {e ∈ F | panel e = C}.ncard + 3 ∧
        (∀ J ∈ I, J.Nonempty ∧ J.OrdConnected) ∧ I.PairwiseDisjoint id ∧
        ⋃₀ I = Set.Icc (r.R.lo C) (r.R.hi C) ∧
        ∀ J ∈ I, ∀ e ∈ {e ∈ F | panel e = C}, J ⊆ W e ∨ Disjoint J (W e) := by
    apply open_atoms {e ∈ F | panel e = C} (fin.sep _) W (r.range.range C hc)
    intro e he
    have eq : panel e = C := he.2
    simpa only [eq] using spans e he.1
  choose! I finite count order apart cover test using panelAtoms
  let Q : Set (Set Cell × Set ℝ) := {p | p.1 ∈ A.U ∧ p.2 ∈ I p.1}
  have dataQ : Q.Finite ∧ Q.ncard ≤ 12 * F.ncard + 3 * A.U.ncard :=
    axis_count A.U F panel I A.finite fin finite count
  let Q' := Q ×ˢ (Set.univ : Set Bool)
  let form (p : (Set Cell × Set ℝ) × Bool) := slotBand p.1.1 p.2 p.1.2
  let G := form '' Q'
  have finiteQ' : Q'.Finite := dataQ.1.prod Set.finite_univ
  have finiteG : G.Finite := finiteQ'.image form
  have size : G.ncard ≤ 24 * F.ncard + 6 * A.U.ncard := by
    calc
      G.ncard ≤ Q'.ncard := Set.ncard_image_le finiteQ'
      _ = Q.ncard * 2 := by
        change (Q ×ˢ (Set.univ : Set Bool)).ncard = _
        rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
      _ ≤ 24 * F.ncard + 6 * A.U.ncard := by have := dataQ.2; omega
  refine ⟨G, ⟨⟨finiteG, ?_, ?_⟩, ?_⟩, size, ?_⟩
  · rintro _ ⟨⟨⟨C, J⟩, b⟩, ⟨⟨hc, hj⟩, _⟩, rfl⟩
    exact slotBand_band (order C hc J hj).1 (order C hc J hj).2
  · rintro _ ⟨⟨⟨C, J⟩, b⟩, ⟨⟨hc, hj⟩, _⟩, rfl⟩ _
      ⟨⟨⟨K, H⟩, d⟩, ⟨⟨_, hh⟩, _⟩, rfl⟩ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have samePanel : C = K := hx.1.symm.trans hy.1
    have sameCopy : b = d := hx.2.1.symm.trans hy.2.1
    subst K
    subst d
    have different : J ≠ H := fun eq => ne (by rw [eq])
    exact Set.disjoint_left.mp (apart C hc hj hh different) hx.2.2 hy.2.2
  · ext x
    constructor
    · intro hx
      obtain ⟨J, hg, hJ⟩ := Set.mem_sUnion.mp hx
      obtain ⟨⟨⟨C, J⟩, b⟩, ⟨⟨hc, hj⟩, _⟩, rfl⟩ := hg
      have ht : time x ∈ ⋃₀ I C := Set.mem_sUnion.mpr ⟨J, hj, hJ.2.2⟩
      rw [cover C hc] at ht
      exact ⟨hJ.1.symm ▸ hc, hJ.1.symm ▸ ht⟩
    · intro hx
      have ht : time x ∈ ⋃₀ I x.1.1 := by rw [cover x.1.1 hx.1]; exact hx.2
      obtain ⟨J, hj, hxj⟩ := Set.mem_sUnion.mp ht
      exact Set.mem_sUnion.mpr ⟨slotBand x.1.1 x.2 J,
        ⟨((x.1.1, J), x.2), ⟨⟨hx.1, hj⟩, Set.mem_univ _⟩, rfl⟩, rfl, rfl, hxj⟩
  · rintro _ ⟨⟨⟨C, J⟩, b⟩, ⟨⟨hc, hJ⟩, _⟩, rfl⟩ x hx y hy e he eq
    rcases test C hc J hJ e ⟨he, eq.symm.trans hx.1⟩ with included | dis
    · exact ⟨fun _ => included hy.2.2, fun _ => included hx.2.2⟩
    · exact ⟨fun h => (Set.disjoint_left.mp dis hx.2.2 h).elim,
        fun h => (Set.disjoint_left.mp dis hy.2.2 h).elim⟩

end Lax610153Proofs
