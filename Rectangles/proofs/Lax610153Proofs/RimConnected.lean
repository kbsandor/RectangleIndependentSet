import Lax610153.Tiling
import Mathlib.Topology.Order.IntermediateValue

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines
open Lax610153.Regions Lax610153.Definitions Lax610153.Ranking

/-- Consecutive sides of the rim meet at corners. -/
theorem rim_connected {B : Box ℝ} (h : proper B) : IsPreconnected (rim B) := by
  let bottom : Region := Set.Icc B.x.lo B.x.hi ×ˢ {B.y.lo}
  let left : Region := {B.x.lo} ×ˢ Set.Icc B.y.lo B.y.hi
  let top : Region := Set.Icc B.x.lo B.x.hi ×ˢ {B.y.hi}
  let right : Region := {B.x.hi} ×ˢ Set.Icc B.y.lo B.y.hi
  have hrim : rim B = ((bottom ∪ left) ∪ top) ∪ right := by
    unfold rim boxSet openBox bottom left top right
    rw [Set.prod_sdiff_prod, Set.Icc_sdiff_Ioo_same h.1.le, Set.Icc_sdiff_Ioo_same h.2.le]
    simp only [Set.insert_eq, Set.prod_union, Set.union_prod, Set.union_left_comm, Set.union_comm]
  have hbottom : IsPreconnected bottom := isPreconnected_Icc.prod isPreconnected_singleton
  have hleft : IsPreconnected left := isPreconnected_singleton.prod isPreconnected_Icc
  have htop : IsPreconnected top := isPreconnected_Icc.prod isPreconnected_singleton
  have hright : IsPreconnected right := isPreconnected_singleton.prod isPreconnected_Icc
  have hxlo : B.x.lo ∈ Set.Icc B.x.lo B.x.hi := ⟨le_rfl, h.1.le⟩
  have hxhi : B.x.hi ∈ Set.Icc B.x.lo B.x.hi := ⟨h.1.le, le_rfl⟩
  have hylo : B.y.lo ∈ Set.Icc B.y.lo B.y.hi := ⟨le_rfl, h.2.le⟩
  have hyhi : B.y.hi ∈ Set.Icc B.y.lo B.y.hi := ⟨h.2.le, le_rfl⟩
  have hbottomLeft : IsPreconnected (bottom ∪ left) :=
    hbottom.union (B.x.lo, B.y.lo) ⟨hxlo, Set.mem_singleton _⟩ ⟨Set.mem_singleton _, hylo⟩ hleft
  have hbottomLeftTop : IsPreconnected ((bottom ∪ left) ∪ top) :=
    hbottomLeft.union (B.x.lo, B.y.hi) (Or.inr ⟨Set.mem_singleton _, hyhi⟩)
      ⟨hxlo, Set.mem_singleton _⟩ htop
  rw [hrim]
  exact hbottomLeftTop.union (B.x.hi, B.y.hi) (Or.inr ⟨hxhi, Set.mem_singleton _⟩)
    ⟨Set.mem_singleton _, hyhi⟩ hright

/-- A closed box is preconnected, including when a coordinate interval is empty. -/
theorem box_connected (B : Box ℝ) : IsPreconnected (boxSet B) :=
  isPreconnected_Icc.prod isPreconnected_Icc

end Lax610153Proofs
