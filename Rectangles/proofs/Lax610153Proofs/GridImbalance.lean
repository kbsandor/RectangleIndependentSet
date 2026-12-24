import Lax610153.CellGrid
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax610153Proofs
open Lax610153.CellGrid
open scoped BigOperators

/-- Every lower-left corner of an occupied cell contributes its four grid vertices. -/
def gridVerts (W : Finset Site) : Finset Site :=
  W ∪ W.image east ∪ W.image north ∪ W.image (fun p => east (north p))

/-- Contributions of incident cells, shared sides, and a fully occupied vertex. -/
def imbalance (W : Finset Site) (p : Site) : ℤ :=
  let a := incident p true true ∈ W
  let b := incident p false true ∈ W
  let c := incident p false false ∈ W
  let d := incident p true false ∈ W
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) -
    2 * ((if a ∧ b then 1 else 0) + (if b ∧ c then 1 else 0) +
      (if c ∧ d then 1 else 0) + (if d ∧ a then 1 else 0)) +
    4 * (if a ∧ b ∧ c ∧ d then 1 else 0)

private def corner (r u : Bool) (q : Site) : Site :=
  (if r then q.1 else q.1 + 1, if u then q.2 else q.2 + 1)

private theorem incident_corner (r u : Bool) (q : Site) :
    incident (corner r u q) r u = q := by
  cases r <;> cases u <;> simp [incident, corner]

private theorem corner_incident (r u : Bool) (p : Site) :
    corner r u (incident p r u) = p := by
  cases r <;> cases u <;> simp [incident, corner]

private theorem corner_mem_image {F : Finset Site} {p : Site} {r u : Bool} :
    p ∈ F.image (corner r u) ↔ incident p r u ∈ F := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simpa only [incident_corner] using hq
  · intro hp
    exact Finset.mem_image.mpr ⟨incident p r u, hp, corner_incident r u p⟩

theorem grid_vertex_mem {W : Finset Site} {p : Site} {r u : Bool}
    (h : incident p r u ∈ W) : p ∈ gridVerts W := by
  have mem := (corner_mem_image (F := W)).mpr h
  simp only [gridVerts, Finset.mem_union]
  cases r <;> cases u
  · exact Or.inr mem
  · exact Or.inl (Or.inl (Or.inr mem))
  · exact Or.inl (Or.inr mem)
  · exact Or.inl (Or.inl (Or.inl (by simpa [incident] using h)))

private theorem sum_at_corners (W F : Finset Site) (r u : Bool) (sub : F ⊆ W)
    (P : Site → Prop) [DecidablePred P] (fiber : ∀ p, P p ↔ incident p r u ∈ F) :
    (∑ p ∈ gridVerts W, if P p then (1 : ℤ) else 0) = (F.card : ℤ) := by
  have support : (gridVerts W).filter P = F.image (corner r u) := by
    ext p
    rw [Finset.mem_filter, corner_mem_image, fiber]
    exact ⟨And.right, fun h => ⟨grid_vertex_mem (sub h), h⟩⟩
  have inj : Function.Injective (corner r u) := fun a b eq => by
    simpa only [incident_corner] using congrArg (fun p => incident p r u) eq
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Int.mul_one, support,
    Finset.card_image_of_injective _ inj]

/-- Every cell and filled square has four incidences. Each horizontal or
vertical adjacency has two endpoints, with coefficient minus two at each. -/
theorem grid_imbalance (W : Finset Site) :
    (∑ p ∈ gridVerts W, imbalance W p) =
      4 * ((W.card : ℤ) - (across W).card - (upwards W).card + (filled W).card) := by
  have horizontal : across W ⊆ W := Finset.filter_subset _ _
  have vertical : upwards W ⊆ W := Finset.filter_subset _ _
  have square : filled W ⊆ W := Finset.filter_subset _ _
  have east_nw (p : Site) : east (incident p false true) = incident p true true := by
    simp [east, incident]
  have east_sw (p : Site) : east (incident p false false) = incident p true false := by
    simp [east, incident]
  have north_sw (p : Site) : north (incident p false false) = incident p false true := by
    simp [north, incident]
  have north_se (p : Site) : north (incident p true false) = incident p true true := by
    simp [north, incident]
  have a := sum_at_corners W W true true (Finset.Subset.refl _) _ (fun _ => Iff.rfl)
  have b := sum_at_corners W W false true (Finset.Subset.refl _) _ (fun _ => Iff.rfl)
  have c := sum_at_corners W W false false (Finset.Subset.refl _) _ (fun _ => Iff.rfl)
  have d := sum_at_corners W W true false (Finset.Subset.refl _) _ (fun _ => Iff.rfl)
  have ab := sum_at_corners W (across W) false true horizontal
    (fun p => incident p true true ∈ W ∧ incident p false true ∈ W)
    (fun p => by simp [across, east_nw, and_comm])
  have bc := sum_at_corners W (upwards W) false false vertical
    (fun p => incident p false true ∈ W ∧ incident p false false ∈ W)
    (fun p => by simp [upwards, north_sw, and_comm])
  have cd := sum_at_corners W (across W) false false horizontal
    (fun p => incident p false false ∈ W ∧ incident p true false ∈ W)
    (fun p => by simp [across, east_sw])
  have da := sum_at_corners W (upwards W) true false vertical
    (fun p => incident p true false ∈ W ∧ incident p true true ∈ W)
    (fun p => by simp [upwards, north_se])
  have abcd := sum_at_corners W (filled W) false false square
    (fun p => incident p true true ∈ W ∧ incident p false true ∈ W ∧
      incident p false false ∈ W ∧ incident p true false ∈ W)
    (fun p => by simp [filled, north_sw, east_sw, east_nw, and_assoc, and_left_comm, and_comm])
  simp only [imbalance, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    a, b, c, d, ab, bc, cd, da, abcd]
  ring

end Lax610153Proofs
