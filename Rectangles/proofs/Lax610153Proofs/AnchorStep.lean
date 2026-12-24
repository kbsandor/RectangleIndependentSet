import Lax610153.PrefixOrder
import Lax610153Proofs.ReturnBlocks

namespace Lax610153Proofs
open Lax610153.CyclicStrip Lax610153.PrefixOrder Lax610153.Returns
open scoped Classical

variable {s : ℕ} {C : Cycle s}

private theorem offset_cast (C : Cycle s) (x : ℝ) :
    (offset C x : ℤ) = (C.num x - (C.shift.val : ℤ)) % (s : ℤ) := by
  have positive : (0 : ℤ) < s := Int.natCast_pos.mpr (Nat.zero_lt_of_lt C.shift.isLt)
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ positive.ne')

/-- A return within its cluster advances the interval index but leaves
the parameter in the first interval unchanged. -/
theorem anchor_step (reg : Regular C) {x : ℝ} (h : C.h x ∈ cluster C x) :
    anchor C x = anchor C (C.h x) := by
  by_cases fixed : C.h x = x
  · rw [fixed]
  have quot : (C.num (C.h x) - (C.shift.val : ℤ)) / (s : ℤ) =
      (C.num x - (C.shift.val : ℤ)) / (s : ℤ) := by
    simp only [cluster, block, if_neg fixed, Set.mem_ofPred_eq] at h
    exact h.2
  have before := Int.emod_add_mul_ediv (C.num x - (C.shift.val : ℤ)) (s : ℤ)
  have after := Int.emod_add_mul_ediv (C.num (C.h x) - (C.shift.val : ℤ)) (s : ℤ)
  rw [quot] at after
  have next := reg.numbering.next x fixed
  have offsetNext : offset C (C.h x) = offset C x + 1 := by
    have a := offset_cast C x
    have b := offset_cast C (C.h x)
    omega
  unfold anchor
  rw [offsetNext, Function.iterate_succ_apply, C.h.symm_apply_apply]

/-- On one numbered interval, the anchor comparison is monotone in the
original time. This also covers the singleton cluster at a fixed point. -/
theorem anchor_fiber_at (reg : Regular C) (z cut : ℝ) (i : Fin s) :
    {x ∈ cluster C z | offset C x = i.val ∧ anchor C x ≤ cut}.OrdConnected := by
  constructor
  intro x hx y hy w hw
  by_cases fixed : C.h z = z
  · have xz : x = z := by simpa [cluster, block, fixed] using hx.1
    have yz : y = z := by simpa [cluster, block, fixed] using hy.1
    have wz : w = z := le_antisymm (hw.2.trans_eq yz) (xz.symm.trans_le hw.1)
    exact (xz.trans wz.symm) ▸ hx
  have members (x : ℝ) (hx : x ∈ cluster C z) :
      x ∈ component C.h z ∧ (C.num x - (C.shift.val : ℤ)) / (s : ℤ) =
        (C.num z - (C.shift.val : ℤ)) / (s : ℤ) := by
    simpa only [cluster, block, if_neg fixed, Set.mem_ofPred_eq] using hx
  have numberEq : C.num x = C.num y := by
    have quot := (members x hx.1).2.trans (members y hy.1).2.symm
    have rem := (offset_cast C x).symm.trans <|
      (congrArg (fun n : ℕ => (n : ℤ)) (hx.2.1.trans hy.2.1.symm)).trans (offset_cast C y)
    have xParts := Int.emod_add_mul_ediv (C.num x - (C.shift.val : ℤ)) (s : ℤ)
    have yParts := Int.emod_add_mul_ediv (C.num y - (C.shift.val : ℤ)) (s : ℤ)
    rw [quot, rem] at xParts
    omega
  obtain ⟨_, _, I, orbit, key⟩ := reg.numbering.intervals z fixed
  have wCluster : w ∈ cluster C z :=
    (block_interval reg.numbering (Nat.zero_lt_of_lt C.shift.isLt) C.shift z).out hx.1 hy.1 hw
  have wNum : C.num w = C.num y := by
    apply (key w (members w wCluster).1 _).mp
    exact (orbit.intervals (C.num y)).2.out ((key x (members x hx.1).1 _).mpr numberEq)
      ((key y (members y hy.1).1 _).mpr rfl) hw
  have wOff : offset C w = i.val := by
    unfold offset at *
    rw [wNum]
    exact hy.2.1
  refine ⟨wCluster, wOff, ?_⟩
  have order := C.h.symm.monotone.iterate i.val
  have compare : anchor C w ≤ anchor C y := by
    unfold anchor
    rw [wOff, hy.2.1]
    exact order hw.2
  exact compare.trans hy.2.2

theorem anchor_fiber (reg : Regular C) (z : ℝ) (i : Fin s) :
    {x ∈ cluster C z | offset C x = i.val ∧ anchor C x ≤ anchor C z}.OrdConnected :=
  anchor_fiber_at reg z (anchor C z) i

end Lax610153Proofs
