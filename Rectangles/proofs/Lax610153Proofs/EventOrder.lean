import Lax610153Proofs.ComponentPieces
import Lax610153Proofs.FreeBands
import Lax610153Proofs.PrefixCorrection

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Spines Lax610153.SweepCharges
variable {ι : Type} {V : Finset ι}

private theorem finite_rank (V : Finset ι) : ∃ r : ι → ℕ, Set.InjOn r (V : Set ι) := by
  let e := Fintype.equivFin ↥V
  let r (i : ι) := if hi : i ∈ V then (e ⟨i,hi⟩).val else 0
  refine ⟨r,?_⟩
  intro i hi j hj eq
  change i ∈ V at hi
  change j ∈ V at hj
  simp only [r,dif_pos hi,dif_pos hj] at eq
  exact congrArg Subtype.val (e.injective (Fin.ext eq))

/-- Order the attained regions by inclusion. Equal events are separated
by a finite rank of the input index, with the same region for every tie. -/
theorem order_events (V : Finset ι) (U : ι → Region)
    (chain : ∀ i ∈ V, ∀ j ∈ V, U i ⊆ U j ∨ U j ⊆ U i) :
    ∃ T : ι → Finset ι,
      (∀ i ∈ V, T i ⊆ V ∧ i ∈ T i) ∧
      (∀ i ∈ V, ∀ j ∈ V,
        (T i ⊆ T j ∧ U i ⊆ U j) ∨ (T j ⊆ T i ∧ U j ⊆ U i)) ∧
      (∀ i ∈ V, ∀ j ∈ V, i ≠ j → j ∉ T i ∨ i ∉ T j) ∧
      (∀ i ∈ V, ∀ j ∈ V, (j ∈ T i → U j ⊆ U i) ∧ (j ∉ T i → U i ⊆ U j)) := by
  obtain ⟨r,inj⟩ := finite_rank V
  let before (i j : ι) := U i ⊆ U j ∧ (U j ⊆ U i → r i ≤ r j)
  let T (i : ι) := V.filter (fun j => before j i)
  have total (i) (hi : i ∈ V) (j) (hj : j ∈ V) : before i j ∨ before j i := by
    by_cases sub : U i ⊆ U j
    · by_cases back : U j ⊆ U i
      · exact (le_total (r i) (r j)).imp (fun a => ⟨sub,fun _ => a⟩) (fun b => ⟨back,fun _ => b⟩)
      exact Or.inl ⟨sub,fun h => (back h).elim⟩
    exact Or.inr ⟨(chain i hi j hj).resolve_left sub,fun h => (sub h).elim⟩
  have nested {i j} (h : before i j) : T i ⊆ T j ∧ U i ⊆ U j := by
    refine ⟨?_,h.1⟩
    intro b hb
    obtain ⟨mem,first⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨mem,first.1.trans h.1,fun last =>
      (first.2 (h.1.trans last)).trans (h.2 (last.trans first.1))⟩
  refine ⟨T,?_,fun i hi j hj => (total i hi j hj).imp nested nested,?_,?_⟩
  · exact fun i hi => ⟨Finset.filter_subset _ _,Finset.mem_filter.mpr ⟨hi,Set.Subset.rfl,fun _ => le_rfl⟩⟩
  · intro i hi j hj diff
    by_cases a : j ∈ T i
    · right
      intro b
      have ij := (Finset.mem_filter.mp b).2
      have ji := (Finset.mem_filter.mp a).2
      exact diff (inj hi hj (le_antisymm (ij.2 ji.1) (ji.2 ij.1)))
    exact Or.inl a
  intro i hi j hj
  exact ⟨fun a => (Finset.mem_filter.mp a).2.1,fun b =>
    ((total i hi j hj).resolve_right (fun back => b (Finset.mem_filter.mpr ⟨hj,back⟩))).1⟩

/-- A marker may lie off its segment. Agreement on a box meeting the
segment determines its side unless the box or the segment meets a cut. -/
theorem marker_decision {P Q H : Region} {x : Point} {e : Segment} {entered : Prop}
    (closed : IsClosed Q) (hit : (points e ∩ H).Nonempty)
    (marker : x ∈ H) (event : x ∈ frontier Q)
    (order : (entered → Q ⊆ P) ∧ (¬ entered → P ⊆ Q))
    (test : H ⊆ interior P ∨ Disjoint H P) (safe : respects e P) :
    (entered → points e ⊆ interior P) ∧ (¬ entered → Disjoint (points e) P) := by
  obtain ⟨p,hp,mem⟩ := hit
  constructor
  · intro yes
    have atP := order.1 yes (closed.closure_eq ▸ event.1 : x ∈ Q)
    have inside := test.resolve_right fun sep => Set.disjoint_left.mp sep marker atP
    exact safe.resolve_right fun sep => Set.disjoint_left.mp sep hp (interior_subset (inside mem))
  intro no
  have apart := test.resolve_left fun inside => event.2 (interior_mono (order.2 no) (inside marker))
  exact safe.resolve_left fun inside => Set.disjoint_left.mp apart mem (interior_subset (inside hp))

end Lax610153Proofs
