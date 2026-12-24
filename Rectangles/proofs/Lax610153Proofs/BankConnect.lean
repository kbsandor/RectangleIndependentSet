import Lax610153.Arms
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Arms Lax610153.Definitions Lax610153.Regions Lax610153.Extensions
open Lax610153.Groups Lax610153.Patterns Lax610153.Sectors

theorem bank_connect {I : Set ℝ} (h : IsPreconnected I) {F : Finset Cell}
    (S : Cell → Set ℝ) (closed : ∀ R ∈ F, IsClosed (S R))
    (cover : ∀ x ∈ I, ∃ R ∈ F, x ∈ S R) (C : Set Cell)
    (meet : ∀ R ∈ F, ∀ Q ∈ F, ∀ x ∈ I, x ∈ S R → x ∈ S Q → R ∈ C → Q ∈ C)
    (start : ∃ x ∈ I, ∃ R ∈ F, x ∈ S R ∧ R ∈ C) :
    ∀ x ∈ I, ∀ R ∈ F, x ∈ S R → R ∈ C := by
  classical
  let U := ⋃ R ∈ (F : Set Cell) ∩ C, S R
  let V := ⋃ R ∈ (F : Set Cell) \ C, S R
  have closedU : IsClosed U :=
    (F.finite_toSet.inter_of_left C).isClosed_biUnion fun R hR => closed R hR.1
  have closedV : IsClosed V :=
    F.finite_toSet.sdiff.isClosed_biUnion fun R hR => closed R hR.1
  have unionCover : I ⊆ U ∪ V := by
    intro x hx
    obtain ⟨R, hR, hxR⟩ := cover x hx
    by_cases hC : R ∈ C
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hC⟩, hxR⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hC⟩, hxR⟩)
  obtain ⟨y, hy, Q, hQ, hyQ, hQC⟩ := start
  have hyU : y ∈ U := Set.mem_iUnion₂.mpr ⟨Q, ⟨hQ, hQC⟩, hyQ⟩
  intro x hx R hR hxR
  by_contra hRC
  have hxV : x ∈ V := Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hRC⟩, hxR⟩
  obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.mp h U V closedU closedV
    unionCover ⟨y, hy, hyU⟩ ⟨x, hx, hxV⟩
  obtain ⟨P, hP, hzP⟩ := Set.mem_iUnion₂.mp hzU
  obtain ⟨T, hT, hzT⟩ := Set.mem_iUnion₂.mp hzV
  exact hT.2 (meet P hP.1 T hT.1 z hz hzP hzT hP.2)

theorem bank_closed (R : Cell) (i : Rod) (a : Bool) :
    IsClosed {x : ℝ | BankTile R (along i.bar x) i.bar.vertical a} := by
  have path : Continuous (along i.bar) := by
    change Continuous (fun x => along i.bar x)
    cases v : i.bar.vertical
    · simpa only [along, v, Bool.false_eq_true, ↓reduceIte, id_eq] using continuous_id.prodMk
        (continuous_const : Continuous (fun _ : ℝ => i.bar.level))
    · simpa only [along, v, Bool.false_eq_true, ↓reduceIte, id_eq] using
        (continuous_const : Continuous (fun _ : ℝ => i.bar.level)).prodMk continuous_id
  have normal : Continuous (fun x : ℝ => coord (along i.bar x) i.bar.vertical) := by
    cases v : i.bar.vertical <;> simpa [along, coord, v] using
      (continuous_const : Continuous (fun _ : ℝ => i.bar.level))
  have box : IsClosed (boxSet R) := isClosed_Icc.prod isClosed_Icc
  exact (box.preimage path).inter (isClosed_eq continuous_const normal)

end Lax610153Proofs
