import Lax610153.Lines
import Lax610153Proofs.Rays

namespace Lax610153Proofs
open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines Lax610153.Regions
open Lax610153.Definitions Lax610153.Ranking Lax610153.Lines

theorem along_cross {s t : Segment} {x y : ℝ} (hp : along s x = along t y) :
    onLine s t ∨ x = t.level := by
  cases hs : s.vertical <;> cases ht : t.vertical <;> simp [along, hs, ht, onLine] at hp ⊢
  · exact Or.inl hp.2.symm
  · exact hp.1
  · exact hp.2
  · exact Or.inl hp.1.symm

theorem along_rim {s : Segment} {B : Box ℝ} {x : ℝ} (hp : along s x ∈ rim B)
    (inside : ∃ z ∈ points s, z ∈ openBox B) :
    x ∈ ({B.x.lo, B.x.hi, B.y.lo, B.y.hi} : Set ℝ) := by
  obtain ⟨z, hz, hzB⟩ := inside
  obtain ⟨w, _, hw⟩ := on_rod hz
  rw [← hw] at hzB
  cases hs : s.vertical
  · simp only [along, hs, Bool.false_eq_true, if_false, rim, boxSet, openBox,
      Set.mem_sdiff, Set.mem_prod] at hp hzB
    have he : x ∈ ({B.x.lo, B.x.hi} : Set ℝ) := by
      rw [← Set.Icc_sdiff_Ioo_same (hzB.1.1.le.trans hzB.1.2.le)]
      exact ⟨hp.1.1, fun h => hp.2 ⟨h, hzB.2⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he ⊢
    exact he.imp_right Or.inl
  · simp only [along, hs, if_true, rim, boxSet, openBox, Set.mem_sdiff, Set.mem_prod] at hp hzB
    have he : x ∈ ({B.y.lo, B.y.hi} : Set ℝ) := by
      rw [← Set.Icc_sdiff_Ioo_same (hzB.2.1.le.trans hzB.2.2.le)]
      exact ⟨hp.1.2, fun h => hp.2 ⟨hzB.1, h⟩⟩
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he)

end Lax610153Proofs
