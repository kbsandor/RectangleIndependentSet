import Lax610153Proofs.NetParity
import Lax610153Proofs.FillEven

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}

/-- Every wall has a second edge at either end. The proof uses
connectivity after omitting a vertex and a third vertex. -/
theorem second_wall (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (hit : H p q) : ∃ u, H p u ∧ u ≠ q := by
  obtain ⟨z,mem,diff,diff'⟩ := third p q
  have path := ro q p ⟨q,hit⟩ z mem (grid_no_self (net.unit hit)) diff'
  rcases Relation.ReflTransGen.cases_head path with eq | ⟨u,step,_⟩
  · exact (diff eq.symm).elim
  · exact ⟨u,step.1,step.2.2⟩

/-- Every wall lies in the boundary of a finite shade. Membership in
that shade is constant on each chamber. -/
theorem wall_shade (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (hit : H p q) : ∃ T : Finset Site, edge T p q ∧ ∀ x y, edge T x y → H x y := by
  obtain ⟨z,hz,diff⟩ := second_wall net ro third hit
  obtain ⟨F,draw,sub,even,through⟩ := through_pair net ro hit hz diff.symm
  obtain ⟨T,rfl⟩ := fill_even draw even
  exact ⟨T,(through q).mpr (Or.inl rfl),sub⟩

theorem separate_wall (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) (x : Site) :
    (H x (east x) → x ∈ C → south x ∉ C) ∧ (H x (north x) → x ∈ C → west x ∉ C) := by
  constructor
  · intro hit hx hy
    obtain ⟨T,e,sub⟩ := wall_shade net ro third hit
    exact (rim_east T x).mp e (shade_constant face sub hx hy)
  · intro hit hx hy
    obtain ⟨T,e,sub⟩ := wall_shade net ro third hit
    exact (rim_north T x).mp e (shade_constant face sub hx hy)

end Lax610153Proofs
