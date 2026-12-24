import Lax610153Proofs.ReturnBlocks
import Lax610153.Trimming
import Lax610153Proofs.FiniteBlocks

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
open Lax610153.Trimming
variable {I J : Set ℝ} {n : ℝ → ℤ} {r : Fin s} {y : ℝ}

theorem whole_subset (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (r : Fin s) (I : Set ℝ) :
    whole h n r I ⊆ I ∩ h '' I := fun x hx => hx (block_partition_at r x).1

theorem whole_interval (num : Numbering h n) (hs : 0 < s) (r : Fin s)
    (hi : I.OrdConnected) : (whole h n r I).OrdConnected := by
  exact whole_block_interval (block h n s r) (I ∩ h '' I) (block_interval num hs r)
    (fun x => (block_partition_at r x).1) (fun x => (block_partition_at r x).2) (by infer_instance)

theorem fixed_in_whole (n : ℝ → ℤ) (r : Fin s) (hx : x ∈ I) (fixed : h x = x) :
    x ∈ whole h n r I := by
  change block h n s r x ⊆ I ∩ h '' I
  rw [block,if_pos fixed]
  exact Set.singleton_subset_iff.mpr ⟨hx,x,hx,fixed⟩

/-- Both kinds of crossings of the stored part are eliminated by
the same residue test. In the incoming case the start lies in I. -/
theorem whole_crossing (n : ℝ → ℤ) (r : Fin s) (I : Set ℝ)
    (edge : (x ∈ whole h n r I ∧ h x ∉ whole h n r I) ∨
      (x ∉ whole h n r I ∧ h x ∈ whole h n r I)) :
    x ∈ I ∧ h x ∉ block h n s r x := by
  constructor
  · rcases edge with ⟨a,_⟩|⟨_,b⟩
    · exact (whole_subset h n r I a).1
    · obtain ⟨y,iy,e⟩ := (whole_subset h n r I b).2
      exact h.injective e ▸ iy
  intro inside
  have e := (block_partition_at r x).2 (h x) inside
  have together : x ∈ whole h n r I ↔ h x ∈ whole h n r I := by
    change (block h n s r x ⊆ _) ↔ (block h n s r (h x) ⊆ _)
    rw [e]
  exact edge.elim (fun p => p.2 (together.mp p.1)) (fun p => p.1 (together.mpr p.2))

theorem outside_interval (hj : J.OrdConnected) (out : x ∉ J) :
    x ∈ beforeAll J ∨ x ∈ afterAll J := by
  by_cases left : ∀ y ∈ J, x < y
  · exact Or.inl left
  push Not at left
  obtain ⟨y,hy,le⟩ := left
  exact Or.inr fun z hz => lt_of_not_ge fun a => out (hj.out hy hz ⟨le,a⟩)

theorem remainder_parts (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (r : Fin s) (hi : I.OrdConnected) :
    let J := I ∩ h '' I
    I \ whole h n r I ⊆
      (partialBlocks h n r J (beforeAll J) ∪ partialBlocks h n r J (afterAll J)) ∪
      ((I ∩ beforeAll (h '' I)) ∪ (I ∩ afterAll (h '' I))) := by
  intro J x hx
  by_cases im : x ∈ h '' I
  · have out : ¬block h n s r x ⊆ J := hx.2
    obtain ⟨y,hy,away⟩ := Set.not_subset.mp out
    exact Or.inl ((outside_interval (by unfold J; infer_instance) away).imp
      (fun a => ⟨⟨hx.1,im⟩,y,hy,a⟩) (fun a => ⟨⟨hx.1,im⟩,y,hy,a⟩))
  exact Or.inr ((outside_interval (by infer_instance) im).imp
    (fun a => ⟨hx.1,a⟩) (fun a => ⟨hx.1,a⟩))

end Lax610153Proofs
