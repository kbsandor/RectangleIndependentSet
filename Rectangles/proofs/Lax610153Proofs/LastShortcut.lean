import Lax610153.Shortcuts
import Lax610153Proofs.AxisLinks
import Lax610153Proofs.TrimLink

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Shells Lax610153.Regions
open Lax610153.LinkChains Lax610153.Shortcuts

theorem shortcut_related_symm {n : ℕ} {A : Family n} {Q : Fin n → Box ℝ}
    {p q : Point} (h : related A Q p q) : related A Q q p := by
  rcases h with eq | ⟨i, hi, atP, atQ⟩
  · exact Or.inl eq.symm
  · exact Or.inr ⟨i, hi, atQ, atP⟩

theorem shortcut_related_trans {n : ℕ} {R : Fin n → Box ℕ} {V A : Family n}
    {F : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (sub : A ⊆ V)
    {p q r : Point} (hp : related A Q p q) (hr : related A Q q r) : related A Q p r := by
  rcases hp with rfl | ⟨i, hi, atP, atQi⟩
  · exact hr
  rcases hr with rfl | ⟨j, hj, atQj, atR⟩
  · exact Or.inr ⟨i, hi, atP, atQi⟩
  have eq : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) ne) atQi atQj
  exact Or.inr ⟨i, hi, atP, eq.symm ▸ atR⟩

/-- A class meeting the walk and missing its endpoint has a last contact
on its highest-index link. -/
theorem last_shortcut {n : ℕ} {R : Fin n → Box ℕ} {V A : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (sub : A ⊆ V)
    {l : ℕ} {x : ℕ → Point} (path : axisChain P l x) {u : Point}
    (hit : u ∈ hull A Q (trace l x)) (out : ¬related A Q u (x l)) :
    ∃ i < l, ∃ w ∈ Set.uIcc (x i) (x (i+1)),
      related A Q u w ∧ (∀ a ∈ A, w ∉ interior (boxSet (Q a))) ∧
      (∀ z ∈ Set.uIcc w (x (i+1)), related A Q u z → z = w) ∧
      ∀ j, i < j → j < l → ∀ z ∈ Set.uIcc (x j) (x (j+1)), ¬related A Q u z := by
  classical
  let hits := (Finset.range l).filter fun i =>
    ∃ z ∈ Set.uIcc (x i) (x (i+1)), related A Q u z
  have hasHit : hits.Nonempty := by
    obtain ⟨a, ⟨i, hi, ha⟩, relatedA⟩ := hit
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, a, ha, relatedA⟩⟩
  let i := hits.max' hasHit
  obtain ⟨iRange, a, ha, relatedA⟩ := Finset.mem_filter.mp
    (Finset.max'_mem hits hasHit)
  have hi : i < l := Finset.mem_range.mp iRange
  have later (j : ℕ) (ij : i < j) (jl : j < l)
      (z : Point) (hz : z ∈ Set.uIcc (x j) (x (j+1))) : ¬related A Q u z := by
    intro relatedZ
    have mem : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jl, z, hz, relatedZ⟩
    exact (not_le_of_gt ij) (Finset.le_max' hits j mem)
  have endOut : ¬related A Q u (x (i+1)) := by
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with before | last
    · exact later (i+1) (Nat.lt_succ_self i) before (x (i+1)) Set.left_mem_uIcc
    · exact (show i + 1 = l from last).symm ▸ out
  have ne : a ≠ x (i+1) := fun eq => endOut (eq ▸ relatedA)
  have different (j : Fin n) (hj : j ∈ A) (atA : a ∈ boxSet (Q j)) :
      x (i+1) ∉ boxSet (Q j) :=
    fun atEnd => endOut (shortcut_related_trans h sub relatedA
      (Or.inr ⟨j, hj, atA, atEnd⟩))
  obtain ⟨axis, interval⟩ := axis_interval (path i hi).1 ha Set.right_mem_uIcc
  obtain ⟨w, hw, _, retain, start, boundary, only⟩ := trim_link h sub axis ne different
  have relatedW : related A Q u w := by
    apply shortcut_related_trans h sub relatedA
    rcases start with eq | ⟨j, hj, atA⟩
    · exact Or.inl eq.symm
    · exact Or.inr ⟨j, hj, atA, retain j hj atA⟩
  refine ⟨i, hi, w, interval hw, relatedW, boundary, ?_, later⟩
  intro z hz relatedZ
  rcases shortcut_related_trans h sub (shortcut_related_symm relatedW) relatedZ
      with eq | ⟨j, hj, atW, atZ⟩
  · exact eq.symm
  · exact only j hj atW z hz atZ

end Lax610153Proofs
