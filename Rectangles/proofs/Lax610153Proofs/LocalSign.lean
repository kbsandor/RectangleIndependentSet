import Lax610153Proofs.WallShade

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.PlaneNet

variable {H G : Net} {p q v : Site} {W C D : Finset Site}
variable {T : Finset Site}

def aroundSite (v x : Site) := x = v ∨ x = west v ∨ x = south v ∨ x = south (west v)

theorem rim_occupied {v : Site} (hit : v ∈ support (edge C)) :
    ∃ x ∈ C, aroundSite v x := by
  by_contra empty
  have no (x : Site) (d : aroundSite v x) : x ∉ C := fun hx => empty ⟨x,hx,d⟩
  have a := no v (Or.inl rfl)
  have b := no (west v) (Or.inr (Or.inl rfl))
  have c := no (south v) (Or.inr (Or.inr (Or.inl rfl)))
  have d := no (south (west v)) (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨u,e⟩ := hit
  rcases grid_neighbor_iff.mp (grid_edge_unit e) with rfl | rfl | rfl | rfl <;>
    simp [a,b,c,d] at e

private theorem propagate_iff {X Y U V R a : Prop}
    (h : (¬(X ↔ Y)) ↔ R ∧ ¬(U ↔ V)) (ok : X ↔ (R ∧ U ↔ a)) : Y ↔ (R ∧ V ↔ a) := by
  by_cases hr : R
  · by_cases hu : U <;> by_cases hv : V <;> simp [hr,hu,hv] at h ok ⊢ <;> tauto
  · simp [hr] at h ok ⊢
    tauto

/-- At each vertex a selected component of the boundary has either
all or none of the incident boundary edges. -/
theorem local_sign {R : Site → Prop} (eq : ∀ x y, edge T x y ↔ R x ∧ edge C x y)
    (v : Site) : ∃ a : Prop, ∀ x, aroundSite v x → (x ∈ T ↔ ((R v ∧ x ∈ C) ↔ a)) := by
  let f (x : Site) := R v ∧ x ∈ C
  let a := (v ∈ T ↔ f v)
  have base : v ∈ T ↔ (f v ↔ a) := by unfold a; tauto
  have step (x y : Site) (h : (¬ (x ∈ T ↔ y ∈ T)) ↔ R v ∧ ¬ (x ∈ C ↔ y ∈ C))
      (ok : x ∈ T ↔ (f x ↔ a)) : y ∈ T ↔ (f y ↔ a) := by
    exact propagate_iff h ok
  have vertical := eq v (north v)
  have horizontal := eq v (east v)
  have other := eq v (west v)
  simp only [rim_north,rim_east,rim_west] at vertical horizontal other
  have w := step _ _ vertical base
  refine ⟨a,?_⟩
  rintro x (rfl | rfl | rfl | rfl)
  · exact base
  · exact w
  · exact step _ _ horizontal base
  · exact step _ _ other w

theorem unoccupied_side (net : Drawing H) (ro : robust H)
    (third : ∀ p q, ∃ z ∈ support H, z ≠ p ∧ z ≠ q)
    (face : chamber H C) (pq : H p q) :
    ∃ x, aroundSite p x ∧ aroundSite q x ∧ x ∉ C := by
  rcases grid_neighbor_iff.mp (net.unit pq) with rfl | rfl | rfl | rfl
  · by_cases hit : p ∈ C
    · refine ⟨south p,Or.inr (Or.inr (Or.inl rfl)),?_,(separate_wall net ro third face p).1 pq hit⟩
      simp [aroundSite,west,south,east]
    exact ⟨p,Or.inl rfl,by simp [aroundSite,east,west],hit⟩
  · have e : H (west p) (east (west p)) := by simpa [east,west] using net.sym pq
    by_cases hit : west p ∈ C
    · exact ⟨south (west p),Or.inr (Or.inr (Or.inr rfl)),Or.inr (Or.inr (Or.inl rfl)),
        (separate_wall net ro third face _).1 e hit⟩
    exact ⟨west p,Or.inr (Or.inl rfl),Or.inl rfl,hit⟩
  · by_cases hit : p ∈ C
    · refine ⟨west p,Or.inr (Or.inl rfl),?_,(separate_wall net ro third face p).2 pq hit⟩
      simp [aroundSite,west,south,north]
    exact ⟨p,Or.inl rfl,by simp [aroundSite,north,south],hit⟩
  · have e : H (south p) (north (south p)) := by simpa [north,south] using net.sym pq
    by_cases hit : south p ∈ C
    · exact ⟨west (south p),Or.inr (Or.inr (Or.inr rfl)),Or.inr (Or.inl rfl),
        (separate_wall net ro third face _).2 e hit⟩
    exact ⟨south p,Or.inr (Or.inr (Or.inl rfl)),Or.inl rfl,hit⟩

end Lax610153Proofs
