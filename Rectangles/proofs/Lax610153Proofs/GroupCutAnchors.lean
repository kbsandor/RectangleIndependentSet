import Lax610153Proofs.PrefixOrder

/-! Real ranks for the existing cyclic-strip prefix order. -/

namespace Lax610153Proofs

open Lax610153.Returns Lax610153.CyclicStrip Lax610153.PrefixOrder

variable {s : ℕ} {C : Cycle s}

private theorem back_number (reg : Regular C) {x : ℝ} (moving : C.h x ≠ x) (l : ℕ) :
    (C.h.symm : ℝ → ℝ)^[l] x ∈ component C.h x ∧
      C.num ((C.h.symm : ℝ → ℝ)^[l] x) = C.num x - l := by
  induction l generalizing x with
  | zero => simpa using (component_self.mpr moving : x ∈ component C.h x)
  | succ l ih =>
    let y := C.h.symm x
    have image : C.h y = x := C.h.apply_symm_apply x
    have moveY : C.h y ≠ y := by
      intro fixed
      have same := image.symm.trans fixed
      exact moving (same.symm ▸ fixed)
    have next : x ∈ component C.h y := image ▸ component_next moveY
    obtain ⟨contained, number⟩ := ih moveY
    have increment := reg.numbering.next y moveY
    rw [image] at increment
    rw [Function.iterate_succ_apply]
    change (C.h.symm : ℝ → ℝ)^[l] y ∈ component C.h x ∧
      C.num ((C.h.symm : ℝ → ℝ)^[l] y) = C.num x - (l + 1 : ℕ)
    exact ⟨(component_same next) ▸ contained, by omega⟩

/-- Pulling a time back to its anchor stays in its own block. -/
theorem anchor_mem_cluster (reg : Regular C) (x : ℝ) : anchor C x ∈ cluster C x := by
  by_cases fixed : C.h x = x
  · have fixedBack : C.h.symm x = x := by
      simpa only [C.h.symm_apply_apply] using congrArg C.h.symm fixed.symm
    have iterate (l : ℕ) : (C.h.symm : ℝ → ℝ)^[l] x = x := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Function.iterate_succ_apply, fixedBack, ih]
    simpa [cluster, block, fixed, anchor] using iterate (offset C x)
  obtain ⟨within, num⟩ := back_number reg fixed (offset C x)
  have positive : (0 : ℤ) < s := Int.natCast_pos.mpr (Nat.zero_lt_of_lt C.shift.isLt)
  have rem : (offset C x : ℤ) = (C.num x - (C.shift.val : ℤ)) % (s : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ positive.ne')
  have num' : C.num (anchor C x) = C.num x - offset C x := num
  have division : C.num (anchor C x) - (C.shift.val : ℤ) =
      (s : ℤ) * ((C.num x - (C.shift.val : ℤ)) / (s : ℤ)) := by
    rw [num', rem]
    have eq := Int.emod_add_mul_ediv (C.num x - (C.shift.val : ℤ)) (s : ℤ)
    omega
  rw [cluster, block, if_neg fixed]
  exact ⟨within, by rw [division, Int.mul_ediv_cancel_left _ positive.ne']⟩

/-- The anchor is a single real sweep rank for a cyclic strip. Distinct
blocks are already ordered by the real positions of their anchors. -/
theorem upto_iff_anchor_le (reg : Regular C) {x z : ℝ} :
    x ∈ upto C z ↔ anchor C x ≤ anchor C z := by
  have own (u : ℝ) : u ∈ cluster C u := (block_partition_at C.shift u).1
  have clusterEq {u v : ℝ} (hv : v ∈ cluster C u) : cluster C u = cluster C v :=
    (block_partition_at C.shift u).2 v hv
  have separated {u v : ℝ} (uv : u < v) (diff : cluster C u ≠ cluster C v) :
      anchor C u < anchor C v := by
    have regCluster (w : ℝ) : (cluster C w).OrdConnected :=
      block_interval reg.numbering (Nat.zero_lt_of_lt C.shift.isLt) C.shift w
    have uAnchor := anchor_mem_cluster reg u
    have vAnchor := anchor_mem_cluster reg v
    have outV : v ∉ cluster C u := fun mem => diff (clusterEq mem)
    have outAnchor : anchor C u ∉ cluster C v := fun mem =>
      diff ((clusterEq uAnchor).trans (clusterEq mem).symm)
    have before : anchor C u < v := by
      apply lt_of_not_ge
      intro ge
      exact outV ((regCluster u).out (own u) uAnchor ⟨uv.le, ge⟩)
    apply lt_of_not_ge
    intro ge
    exact outAnchor ((regCluster v).out vAnchor (own v) ⟨ge, before.le⟩)
  by_cases same : x ∈ cluster C z
  · simp [upto, same]
  · have diff : cluster C x ≠ cluster C z := fun eq => same (eq ▸ own x)
    have ne : x ≠ z := by intro eq; subst x; exact same (own z)
    rcases lt_or_gt_of_ne ne with before | after
    · simp [upto, same, before, (separated before diff).le]
    · simp [upto, same, after.not_gt, (separated after diff.symm).not_ge]

/-- A real cutoff need not be an attained anchor. Its sublevel set
still uses all preceding blocks and part of only the current block. -/
theorem anchor_sublevel (reg : Regular C) (r : ℝ) :
    {x | anchor C x ≤ r} =
      {x | x < r ∧ x ∉ cluster C r} ∪ {x ∈ cluster C r | anchor C x ≤ r} := by
  ext x
  by_cases here : x ∈ cluster C r
  · simp [here]
  have notHere : r ∉ cluster C x := by
    intro mem
    have eq : cluster C x = cluster C r :=
      (block_partition_at (h := C.h) (n := C.num) C.shift x).2 r mem
    apply here
    rw [← eq]
    exact (block_partition_at C.shift x).1
  have order : (cluster C x).OrdConnected :=
    block_interval reg.numbering (Nat.zero_lt_of_lt C.shift.isLt) C.shift x
  have own : x ∈ cluster C x := (block_partition_at C.shift x).1
  have anchorOwn := anchor_mem_cluster reg x
  constructor
  · intro h
    have before : x < r := by
      apply lt_of_not_ge
      intro after
      exact notHere (order.out anchorOwn own ⟨h, after⟩)
    exact Or.inl ⟨before, here⟩
  · rintro (⟨before, _⟩ | ⟨bad, _⟩)
    · change anchor C x ≤ r
      apply le_of_lt
      apply lt_of_not_ge
      intro after
      exact notHere (order.out own anchorOwn ⟨before.le, after⟩)
    · exact (here bad).elim

end Lax610153Proofs
