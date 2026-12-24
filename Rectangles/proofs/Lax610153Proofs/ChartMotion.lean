import Lax610153.Shapes
import Lax610153Proofs.PanelTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Shapes Lax610153.Regions Lax610153.Sectors

private noncomputable def relHomeo (o : ℝ) (a : Bool) : ℝ ≃ₜ ℝ where
  toFun := rel o a
  invFun := fun x => offset o x a
  left_inv := by
    intro x
    cases a <;> simp [rel, offset]
  right_inv := by
    intro x
    cases a <;> simp [rel, offset]
  continuous_toFun := by
    cases a
    · exact continuous_const.sub continuous_id
    · exact continuous_id.sub continuous_const
  continuous_invFun := by
    cases a
    · exact continuous_const.sub continuous_id
    · exact continuous_const.add continuous_id

theorem chart_homeo (o : Point) (a : Dir) : ∃ f : Point ≃ₜ Point, ∀ z, f z = chart o a z :=
  ⟨(relHomeo o.1 a.1).prodCongr (relHomeo o.2 a.2), fun _ => rfl⟩

theorem chart_interior {S T : Set Point} {o : Point} {a : Dir}
    (h : ∀ z, z ∈ S ↔ chart o a z ∈ T) (z : Point) :
    z ∈ interior S ↔ chart o a z ∈ interior T := by
  obtain ⟨f, eq⟩ := chart_homeo o a
  have pre : S = f ⁻¹' T := by
    ext x
    rw [h x, Set.mem_preimage, eq x]
  rw [pre, ← f.preimage_interior, Set.mem_preimage, eq z]

theorem band_inside {z p q : Point} (h : z ∈ interior (band p q)) :
    0 < z.1 ∧ 0 < z.2 ∧ z.1 < q.1 ∧ z.2 < q.2 := by
  have sub : band p q ⊆ anchored q := fun _ hx =>
    ⟨⟨hx.1, hx.2.2.1⟩, ⟨hx.2.1, hx.2.2.2.1⟩⟩
  have hz := interior_mono sub h
  rw [anchored, interior_prod_eq, interior_Icc, interior_Icc] at hz
  exact ⟨hz.1.1, hz.2.1, hz.1.2, hz.2.2⟩

end Lax610153Proofs
