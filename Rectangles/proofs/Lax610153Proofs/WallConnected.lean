import Lax610153.Tiling

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking

private theorem closure_openBox {R : Box ℝ} (hR : proper R) :
    closure (openBox R) = boxSet R := by
  rw [openBox, boxSet, closure_prod_eq, closure_Ioo hR.1.ne, closure_Ioo hR.2.ne]

private theorem box_avoids_open {R S : Box ℝ} (hS : proper S)
    (h : Disjoint (openBox R) (openBox S)) : boxSet S ⊆ (openBox R)ᶜ := by
  rw [← closure_openBox hS]
  refine closure_minimal ?_ (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
  exact fun _ hp hOpen => Set.disjoint_left.mp h hOpen hp

private theorem rim_nonempty {R : Box ℝ} (hR : proper R) : (rim R).Nonempty := by
  refine ⟨(R.x.lo, R.y.lo), ⟨⟨⟨le_rfl, hR.1.le⟩, ⟨le_rfl, hR.2.le⟩⟩, ?_⟩⟩
  exact fun h => lt_irrefl _ h.1.1

theorem wall_connected {B : Box ℝ} {W : Region} (h : Tiled B W) (sub : W ⊆ boxSet B)
    (box : IsPreconnected (boxSet B)) (rims : ∀ R, proper R → IsPreconnected (rim R)) :
    IsPreconnected W := by
  apply isPreconnected_closed_iff.mpr
  rintro U V hU hV hcover ⟨p, hpW, hpU⟩ ⟨q, hqW, hqV⟩
  by_contra hnone
  have side {R : Box ℝ} (hR : Tile B W R) : rim R ⊆ U ∨ rim R ⊆ V := by
    by_cases hleft : rim R ⊆ U
    · exact Or.inl hleft
    · right
      by_contra hright
      obtain ⟨x, hxr, hxu⟩ := Set.not_subset_iff_exists_mem_notMem.mp hleft
      obtain ⟨y, hyr, hyv⟩ := Set.not_subset_iff_exists_mem_notMem.mp hright
      obtain ⟨z, hz, hzu, hzv⟩ := isPreconnected_closed_iff.mp (rims R hR.size) U V hU hV
        (hR.sides.trans hcover) ⟨y, hyr, (hcover (hR.sides hyr)).resolve_right hyv⟩
        ⟨x, hxr, (hcover (hR.sides hxr)).resolve_left hxu⟩
      exact hnone ⟨z, hR.sides hz, hzu, hzv⟩
  let group (A : Region) : Set (Box ℝ) := {R | Tile B W R ∧ rim R ⊆ A}
  let filled (A : Region) : Region := ⋃ R ∈ group A, boxSet R
  have filled_closed (A : Region) : IsClosed (filled A) := by
    have hfin : (group A).Finite := h.finite.subset fun _ hR => hR.1
    exact hfin.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have filled_cover : boxSet B ⊆ filled U ∪ filled V := by
    intro x hx
    obtain ⟨R, hR, hxr⟩ := h.cover x hx
    rcases side hR with hleft | hright
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hleft⟩, hxr⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hright⟩, hxr⟩)
  have wall_mem_rim {R : Box ℝ} (hR : Tile B W R) {x : Point} (hx : x ∈ W)
      (hxR : x ∈ boxSet R) : x ∈ rim R :=
    ⟨hxR, fun hOpen => Set.disjoint_left.mp hR.empty hOpen hx⟩
  have pFilled : p ∈ filled U := by
    obtain ⟨R, hR, hpR⟩ := h.cover p (sub hpW)
    have hleft := (side hR).resolve_right fun hright =>
      hnone ⟨p, hpW, hpU, hright (wall_mem_rim hR hpW hpR)⟩
    exact Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hleft⟩, hpR⟩
  have qFilled : q ∈ filled V := by
    obtain ⟨R, hR, hqR⟩ := h.cover q (sub hqW)
    have hright := (side hR).resolve_left fun hleft =>
      hnone ⟨q, hqW, hleft (wall_mem_rim hR hqW hqR), hqV⟩
    exact Set.mem_iUnion₂.mpr ⟨R, ⟨hR, hright⟩, hqR⟩
  obtain ⟨x, _, hxU, hxV⟩ := isPreconnected_closed_iff.mp box (filled U) (filled V)
    (filled_closed U) (filled_closed V) filled_cover ⟨p, sub hpW, pFilled⟩ ⟨q, sub hqW, qFilled⟩
  obtain ⟨R, hR, hxR⟩ := Set.mem_iUnion₂.mp hxU
  obtain ⟨S, hS, hxS⟩ := Set.mem_iUnion₂.mp hxV
  by_cases heq : R = S
  · subst S
    obtain ⟨z, hz⟩ := rim_nonempty hR.1.size
    exact hnone ⟨z, hR.1.sides hz, hR.2 hz, hS.2 hz⟩
  · have separate := h.disjoint hR.1 hS.1 heq
    have hxRimR : x ∈ rim R := ⟨hxR, box_avoids_open hS.1.size separate hxS⟩
    have hxRimS : x ∈ rim S := ⟨hxS, box_avoids_open hR.1.size separate.symm hxR⟩
    exact hnone ⟨x, hR.1.sides hxRimR, hR.2 hxRimR, hS.2 hxRimS⟩

end Lax610153Proofs
