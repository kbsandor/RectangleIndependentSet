import Lax610153Proofs.GridBlocks
import Lax610153Proofs.TurnSum

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridDescriptions
open scoped Classical

private theorem flag_count {n : ℕ} (U : Finset Site) (p : Site) :
    (change U p).natAbs =
      ∑ b : Bool, if (node (coord n) (coord n) p,b) ∈
        corners (mosaic (coord n) (coord n) U) then (1 : ℕ) else 0 := by
  have expand : change U p =
      (bit U (incident p true true) - bit U (incident p false true)) -
      (bit U (incident p true false) - bit U (incident p false false)) := rfl
  rw [expand,Fintype.sum_bool]
  by_cases a : incident p true true ∈ U <;>
    by_cases b : incident p false true ∈ U <;>
    by_cases c : incident p false false ∈ U <;>
    by_cases d : incident p true false ∈ U <;>
    norm_num [corners,bit,cell_quadrant (coord_mono n) (coord_mono n),a,b,c,d]

private theorem incident_node {n : ℕ} {p : Site} {r u : Bool}
    (h : incident p r u ∈ cells n) : p ∈ nodes n := by
  have hm := Finset.mem_product.mp h
  obtain ⟨xl,xh⟩ := mem_block.mp hm.1
  obtain ⟨yl,yh⟩ := mem_block.mp hm.2
  refine Finset.mem_product.mpr ⟨mem_block.mpr ⟨?_,?_⟩,mem_block.mpr ⟨?_,?_⟩⟩ <;>
    cases r <;> cases u <;> simp [incident] at xl xh yl yh <;> omega

theorem count_sides {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n) :
    Lax610153.GridDescriptions.count n U = sides (mosaic (coord n) (coord n) U) := by
  let P := mosaic (coord n) (coord n) U
  let toCorner (z : Site × Bool) : Point × Bool := (node (coord n) (coord n) z.1,z.2)
  let D := ((nodes n).product (Finset.univ : Finset Bool)).filter fun z => toCorner z ∈ corners P
  have injective : Function.Injective toCorner := by
    intro x y eq
    change (node (coord n) (coord n) x.1,x.2) = (node (coord n) (coord n) y.1,y.2) at eq
    have eqNode := congrArg Prod.fst eq
    exact Prod.ext (Prod.ext ((coord_mono n).injective (congrArg Prod.fst eqNode))
      ((coord_mono n).injective (congrArg Prod.snd eqNode))) (congrArg (fun z : Point × Bool => z.2) eq)
  have full : corners P = toCorner '' (D : Set (Site × Bool)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,eq⟩ := grid_corners (coord_mono n) (coord_mono n) U hz
      have mem : p ∈ nodes n := by
        by_contra out
        have none (r u : Bool) : ¬ quadrant P z.1 r u := by
          rw [← eq,cell_quadrant (coord_mono n) (coord_mono n)]
          exact fun occupied => out (incident_node (sub occupied))
        simp [corners,none] at hz
      have maps : toCorner (p,z.2) = z := Prod.ext eq rfl
      refine ⟨(p,z.2),?_,maps⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,by rw [maps]; exact hz⟩
    · rintro ⟨w,hw,rfl⟩
      exact (Finset.mem_filter.mp hw).2
  have cardinal : sides P = D.card := by
    rw [sides,full,Set.ncard_image_of_injective _ injective,Set.ncard_coe_finset]
  have sumFlags : Lax610153.GridDescriptions.count n U =
      ∑ p ∈ nodes n, ∑ b : Bool, if toCorner (p,b) ∈ corners P then (1 : ℕ) else 0 := by
    exact Finset.sum_congr rfl (fun p _ => flag_count U p)
  change Lax610153.GridDescriptions.count n U = sides P
  rw [sumFlags,cardinal,← Finset.sum_product',← Finset.sum_filter]
  simp [D]

private theorem change_bounds (U : Finset Site) (p : Site) : -2 ≤ change U p ∧ change U p ≤ 2 := by
  have bitBounds (q : Site) : 0 ≤ bit U q ∧ bit U q ≤ 1 := by unfold bit; split <;> omega
  have a := bitBounds p
  have b := bitBounds (Lax610153.PlaneNet.west p)
  have c := bitBounds (Lax610153.PlaneNet.south p)
  have d := bitBounds (Lax610153.PlaneNet.west (Lax610153.PlaneNet.south p))
  unfold change
  omega

theorem encode_bounds {n : ℕ} {U : Finset Site} (_sub : U ⊆ cells n) :
    encode n U ⊆ alphabet n ∧ (encode n U).card ≤ Lax610153.GridDescriptions.count n U := by
  constructor
  · intro entry mem
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1,mem_block.mpr (change_bounds U p)⟩
  · unfold encode
    refine Finset.card_image_le.trans ?_
    have cardFilter : ((nodes n).filter fun p => change U p ≠ 0).card =
        ∑ p ∈ nodes n, if change U p ≠ 0 then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [cardFilter]
    apply Finset.sum_le_sum
    intro p _
    split
    · rename_i nonzero
      exact Nat.one_le_iff_ne_zero.mpr (fun h => nonzero (Int.natAbs_eq_zero.mp h))
    · exact Nat.zero_le _

end Lax610153Proofs
