import Lax610153Proofs.ReturnBlocks
import Lax610153.Trimming

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
open Lax610153.Trimming
variable {I J : Set ℝ} {n : ℝ → ℤ} {r : Fin s} {y : ℝ}

/-- Codes inject the set of interval names into a finite set. -/
theorem count_labels {k : ℕ} (f : ℤ → Fin k) (test : ∀ x ∈ I, ∀ y ∈ I, x ≤ y →
    f (n x) = f (n y) → label h n x = label h n y) :
    (label h n '' I).Finite ∧ (label h n '' I).ncard ≤ k := by
  let g (a : Set ℝ × ℤ) := f a.2
  have inj : Set.InjOn g (label h n '' I) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rcases le_total x y with le|le
    · exact test x hx y hy le eq
    · exact (test y hy x hx le eq.symm).symm
  have all : Set.MapsTo g (label h n '' I) Set.univ := fun _ _ => trivial
  exact ⟨Set.finite_univ.of_injOn all inj, by
    simpa using Set.ncard_le_ncard_of_injOn g (fun a ha => all ha) inj Set.finite_univ⟩

theorem one_block_bound (hs : 0 < s) (r : Fin s)
    (single : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → block h n s r x = block h n s r y) :
    (label h n '' I).Finite ∧ (label h n '' I).ncard ≤ s := by
  have pos : (0:ℤ) < s := by omega
  let f (i : ℤ) : Fin s := ⟨((i-r.val) % (s:ℤ)).toNat, by
    have := Int.emod_lt_of_pos (i-r.val) pos
    omega⟩
  apply count_labels f
  intro x hx y hy le eq
  have inside := (block_partition_at (h := h) (n := n) r y).1
  rw [← single x hx y hy le,block] at inside
  split at inside
  · obtain rfl : y = x := inside
    rfl
  have same := congrArg Fin.val eq
  change ((n x - r.val) % (s:ℤ)).toNat = ((n y - r.val) % (s:ℤ)).toNat at same
  have remX := Int.emod_nonneg (n x-r.val) pos.ne'
  have remY := Int.emod_nonneg (n y-r.val) pos.ne'
  have ax := Int.emod_add_mul_ediv (n x-r.val) (s:ℤ)
  have ay := Int.emod_add_mul_ediv (n y-r.val) (s:ℤ)
  rw [inside.2] at ay
  exact Prod.ext (component_same inside.1) (show n x = n y by omega)

theorem partial_blocks_bound (num : Numbering h n) (hs : 0 < s) (r : Fin s) (J side : Set ℝ)
    (which : side = beforeAll J ∨ side = afterAll J) :
    (label h n '' partialBlocks h n r J side).Finite ∧
      (label h n '' partialBlocks h n r J side).ncard ≤ s := by
  apply one_block_bound hs r
  rintro x ⟨hx,t,ht,lt⟩ y ⟨hy,u,hu,gt⟩ le
  rcases which with rfl|rfl
  · exact ((block_partition_at r y).2 x ((block_interval num hs r y).out hu
      (block_partition_at r y).1 ⟨(gt x hx).le,le⟩)).symm
  · exact (block_partition_at r x).2 y ((block_interval num hs r x).out
      (block_partition_at r x).1 ht ⟨le,(lt y hy).le⟩)

end Lax610153Proofs
