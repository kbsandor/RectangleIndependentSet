import Lax610153Proofs.MovingIntervals
import Lax610153Proofs.ComponentOrder
import Lax610153Proofs.OrbitOrder
import Lax610153Proofs.ReturnResidue

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
/-- Choose exactly one origin for each moving component. The selected
origin depends only on the set, so adjacent intervals receive consistent
indices everywhere, even in the direction of decreasing coordinates. -/
theorem return_numbering (h : ℝ ≃o ℝ) : ∃ n, Numbering h n := by
  classical
  let pick (S : Set ℝ) := if e : S.Nonempty then e.choose else 0
  let z (x : ℝ) := pick (component h x)
  have sel (x : ℝ) (m : h x ≠ x) : z x ∈ component h x := by
    have e : (component h x).Nonempty := ⟨x,component_self.mpr m⟩
    simpa only [z,pick,dif_pos e] using e.choose_spec
  choose! I orbit using moving_intervals h
  have full (x : ℝ) (m : h x ≠ x) : Orbit h (z x) (I (z x)) := by
    apply orbit
    apply component_self.mp
    rw [← component_same (sel x m)]
    exact sel x m
  have choice (x : ℝ) (m : h x ≠ x) : ∃ i, x ∈ I (z x) i := by
    apply ((full x m).whole x).mp
    rw [← component_same (sel x m)]
    exact component_self.mpr m
  choose! n chosen using choice
  have number (x : ℝ) (m : h x ≠ x) (y) (hy : y ∈ component h x) (i : ℤ) :
      y ∈ I (z x) i ↔ n y = i := by
    have ym : h y ≠ y := component_self.mp (by rw [← component_same hy]; exact hy)
    have eq : z x = z y := congrArg pick (component_same hy)
    have mem := chosen y ym
    rw [← eq] at mem
    exact ⟨fun m' => by
      by_contra diff
      exact Set.disjoint_left.mp ((full x m).apart _ _ diff) mem m',
      fun e => e ▸ mem⟩
  refine ⟨n,?_,fun x m => ⟨_,sel x m,_,full x m,number x m⟩⟩
  intro x m
  apply (number x m _ (component_next m) _).mp
  rw [← (full x m).next]
  exact Set.mem_image_of_mem _ (chosen x m)

theorem block_interval {n : ℝ → ℤ} (num : Numbering h n)
    (hs : 0 < s) (r : Fin s) (z : ℝ) : (block h n s r z).OrdConnected := by
  unfold block
  split
  · exact Set.ordConnected_singleton
  · rename_i m
    obtain ⟨_,_,I,o,key⟩ := num.intervals z m
    constructor
    intro x hx y hy u hu
    have mid := (component_order h z).out hx.1 hy.1 hu
    have ord := orbit_order o ((key x hx.1 _).mpr rfl) ((key u mid _).mpr rfl)
      ((key y hy.1 _).mpr rfl) hu.1 hu.2
    exact ⟨mid,(orbit_group hs r ord (hx.2.trans hy.2.symm)).trans hx.2⟩

theorem block_partition_at {n : ℝ → ℤ} (r : Fin s) (z : ℝ) :
    z ∈ block h n s r z ∧ ∀ y ∈ block h n s r z, block h n s r z = block h n s r y := by
  by_cases m : h z = z
  · simp [block,m]
  rw [block,if_neg m]
  refine ⟨⟨component_self.mpr m,rfl⟩,?_⟩
  rintro y ⟨hy,eq⟩
  have ym := component_self.mp (show y ∈ component h y by rw [← component_same hy]; exact hy)
  rw [block,if_neg ym,component_same hy,eq]

theorem leaves_block {n : ℝ → ℤ} (num : Numbering h n) (r : Fin s) (m : h z ≠ z) :
    h z ∉ block h n s r z ↔
      (n z - r.val)/(s : ℤ) ≠ (n z + 1 - r.val)/(s : ℤ) := by
  simp only [block,if_neg m,Set.mem_ofPred_eq,component_next m,true_and,num.next z m]
  exact not_congr eq_comm

end Lax610153Proofs
