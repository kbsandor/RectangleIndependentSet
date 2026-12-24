import Lax610153Proofs.FirstContact

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking

/-- A meeting of perpendicular rays inherits one interior coordinate from each rod. -/
theorem rim_perpendicular_impossible {B : Box ℝ} {e f : Tip}
    (he : points e.rod.bar ⊆ openBox B) (hf : points f.rod.bar ⊆ openBox B)
    {u v : ℝ} (hit : ray e u ∈ rim B) (eq : ray e u = ray f v) :
    e.rod.bar.vertical = f.rod.bar.vertical := by
  have he₀ := he (ray_origin e)
  have hf₀ := hf (ray_origin f)
  have hout : ray e u ∉ openBox B := hit.2
  cases heDir : e.rod.bar.vertical <;> cases hfDir : f.rod.bar.vertical
  · rfl
  · exfalso
    have hE : (ray e u).2 = (ray e 0).2 := by simp [ray, along, heDir]
    have hF : (ray f v).1 = (ray f 0).1 := by simp [ray, along, hfDir]
    apply hout
    exact ⟨by rw [eq, hF]; exact hf₀.1, by rw [hE]; exact he₀.2⟩
  · exfalso
    have hE : (ray e u).1 = (ray e 0).1 := by simp [ray, along, heDir]
    have hF : (ray f v).2 = (ray f 0).2 := by simp [ray, along, hfDir]
    apply hout
    exact ⟨by rw [hE]; exact he₀.1, by rw [eq, hF]; exact hf₀.2⟩
  · rfl

end Lax610153Proofs
