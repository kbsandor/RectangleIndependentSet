import Lax610153Proofs.CellLinked
import Lax610153Proofs.CellEuler
import Lax610153Proofs.GridImbalance
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

variable {f g : ℤ → ℝ} {P : Region}

/-- All sixteen local patterns are allowed. One unoccupied quadrant
contributes minus one and two diagonally opposite cells contribute two. -/
theorem cell_turn (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) (p : Site) :
    let x := node f g p
    let A := mosaic f g W
    (∑ b : Bool, if (x,b) ∈ corners A then (1 : ℤ) else 0) -
      2 * (if reflexAt A x then (1 : ℤ) else 0) = imbalance W p := by
  intro x A
  rw [Fintype.sum_bool]
  by_cases a : incident p true true ∈ W <;>
    by_cases b : incident p false true ∈ W <;>
    by_cases c : incident p false false ∈ W <;>
    by_cases d : incident p true false ∈ W <;>
    simp [corners,reflexAt,imbalance,A,x,Bool.exists_bool,Bool.forall_bool,
      cell_quadrant hf hg,a,b,c,d]

theorem corner_grid_vertex (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site)
    {z : Point × Bool} (hz : z ∈ corners (mosaic f g W)) :
    ∃ p ∈ gridVerts W, node f g p = z.1 := by
  obtain ⟨p,eq⟩ := grid_corners hf hg W hz
  refine ⟨p,?_,eq⟩
  by_contra out
  have empty (r u : Bool) : ¬ quadrant (mosaic f g W) z.1 r u := by
    rw [← eq,cell_quadrant hf hg]
    exact fun hit => out (grid_vertex_mem hit)
  simp [corners,empty] at hz

private theorem sum_occurrences {α β : Type*} (W : Finset α) (f : α → β) (inj : Function.Injective f)
    (S : Set β) (full : ∀ y ∈ S, ∃ x ∈ W, f x = y) :
    (∑ x ∈ W, if f x ∈ S then (1 : ℤ) else 0) = (S.ncard : ℤ) := by
  let T := W.filter fun x => f x ∈ S
  have eq : S = f '' (T : Set α) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := full y hy
      exact ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact (Finset.mem_filter.mp hx).2
  have card : S.ncard = T.card := by
    conv => lhs; rw [eq, Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]
  rw [card,← Finset.sum_filter]
  simp [T]

/-- Exact signed turn identity for an arbitrary finite orthogonal
mosaic, without any connectivity or boundary regularity premise. -/
theorem mosaic_turn_sum (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) :
    let P := mosaic f g W
    (sides P : ℤ) - 2 * ({x | reflexAt P x}.ncard : ℤ) =
      4 * ((W.card : ℤ) - (across W).card - (upwards W).card + (filled W).card) := by
  intro P
  have inject : Function.Injective (node f g) := by
    intro x y eq
    exact Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq))
  have cost : (∑ p ∈ gridVerts W, ∑ b : Bool, if (node f g p,b) ∈ corners P
      then (1 : ℤ) else 0) = (sides P : ℤ) := by
    rw [← Finset.sum_product']
    refine sum_occurrences _ (fun z : Site × Bool => (node f g z.1,z.2)) ?_ (corners P) ?_
    · intro x y eq
      exact Prod.ext (inject (congrArg Prod.fst eq)) (congrArg (fun z : Point × Bool => z.2) eq)
    · intro z hz
      obtain ⟨i,hi,eq⟩ := corner_grid_vertex hf hg W hz
      exact ⟨(i,z.2),Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩,Prod.ext eq rfl⟩
  have neg : (∑ p ∈ gridVerts W, if reflexAt P (node f g p) then (1 : ℤ) else 0) =
      ({x | reflexAt P x}.ncard : ℤ) := by
    refine sum_occurrences _ _ inject {x | reflexAt P x} ?_
    intro x hx
    exact corner_grid_vertex hf hg W (reflexAt_corner hx)
  rw [← cost,← neg,← grid_imbalance,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => cell_turn hf hg W p

/-- TeX lines 913–918, phrased using the manuscript's boundary
complexity. The two incidences at a point contact count separately. -/
theorem connected_turn_bound (reg : IsRegion P) (conn : IsPreconnected (interior P)) :
    sides P ≤ 2 * {x | reflexAt P x}.ncard + 4 := by
  obtain ⟨f,g,W,hf,hg,rfl⟩ := region_grid reg
  have euler := cell_euler W (cell_linked hf hg W conn)
  have identity := mosaic_turn_sum hf hg W
  dsimp only at identity
  omega

end Lax610153Proofs
