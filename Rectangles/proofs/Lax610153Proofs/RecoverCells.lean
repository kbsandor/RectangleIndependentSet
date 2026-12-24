import Lax610153.GridDescriptions
import Lax610153Proofs.GridBlocks

namespace Lax610153Proofs

open Lax610153 Lax610153.CellGrid Lax610153.GridDescriptions
open Lax610153.PlaneNet

private theorem cell_bounds {n : ℕ} {p : Site} :
    p ∈ cells n ↔ (lower n ≤ p.1 ∧ p.1 ≤ upper n-1) ∧
      (lower n ≤ p.2 ∧ p.2 ≤ upper n-1) := by
  change p ∈ (block (lower n) (upper n-1) ×ˢ block (lower n) (upper n-1)) ↔ _
  simp only [Finset.mem_product, mem_block]

private theorem prefix_nodes {n : ℕ} {p : Site} (hp : p ∈ cells n) :
    (nodes n).filter (fun q => q ≤ p) = block (lower n) p.1 ×ˢ block (lower n) p.2 := by
  have bounds := cell_bounds.mp hp
  ext q
  change q ∈ (block (lower n) (upper n) ×ˢ block (lower n) (upper n)).filter
    (fun q => q ≤ p) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, mem_block, Prod.le_def]
  omega

/-- Summing first differences over an integer interval leaves the
difference of the values at its right end and just before its left end. -/
private theorem sum_block_sub {a b : ℤ} (ab : a ≤ b) (f : ℤ → ℤ) :
    (∑ i ∈ block a b, (f i - f (i-1))) = f b - f (a-1) := by
  unfold block
  rw [Finset.sum_image]
  · let g (j : ℕ) := f (a-1+(j:ℤ))
    have index : a-1+((b+1-a).toNat:ℤ) = b := by omega
    calc
      (∑ j ∈ Finset.range (b+1-a).toNat, (f (a+j) - f (a+j-1))) =
          ∑ j ∈ Finset.range (b+1-a).toNat, (g (j+1) - g j) := by
        apply Finset.sum_congr rfl
        intro j _
        have here : a-1+((j+1:ℕ):ℤ) = a+j := by omega
        have before : a-1+(j:ℤ) = a+j-1 := by omega
        simp only [g, here, before]
      _ = g (b+1-a).toNat - g 0 := Finset.sum_range_sub _ _
      _ = f b - f (a-1) := by simp only [g, index, Nat.cast_zero, add_zero]
  · intro i _ j _ eq
    change a+(i:ℤ) = a+(j:ℤ) at eq
    omega

private theorem prefix_changes {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n)
    {p : Site} (hp : p ∈ cells n) :
    (∑ q ∈ block (lower n) p.1 ×ˢ block (lower n) p.2, GridDescriptions.change U q) =
      bit U p := by
  let f (i j : ℤ) := bit U (i,j)
  let g (i j : ℤ) := f i j - f (i-1) j
  have zeroX (j : ℤ) : f (lower n-1) j = 0 := by
    apply if_neg
    intro hit
    have bound := (cell_bounds.mp (sub hit)).1.1
    omega
  have zeroY (i : ℤ) : f i (lower n-1) = 0 := by
    apply if_neg
    intro hit
    have bound := (cell_bounds.mp (sub hit)).2.1
    omega
  have h := cell_bounds.mp hp
  have inner (i : ℤ) :
      (∑ j ∈ block (lower n) p.2, GridDescriptions.change U (i,j)) =
        f i p.2 - f (i-1) p.2 := by
    change (∑ j ∈ block (lower n) p.2, (g i j - g i (j-1))) = _
    rw [sum_block_sub h.2.1]
    simp [g, zeroY]
  rw [Finset.sum_product]
  simp_rw [inner]
  rw [sum_block_sub h.1.1, zeroX, sub_zero]

private theorem encoded_prefix {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n)
    {p : Site} (hp : p ∈ cells n) :
    (∑ e ∈ encode n U, if e.1 ≤ p then e.2 else 0) = bit U p := by
  unfold encode
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    calc
      _ = ∑ q ∈ nodes n, if q ≤ p then GridDescriptions.change U q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases zero : GridDescriptions.change U q = 0 <;> simp [zero]
      _ = ∑ q ∈ (nodes n).filter (fun q => q ≤ p), GridDescriptions.change U q :=
        (Finset.sum_filter _ _).symm
      _ = bit U p := by rw [prefix_nodes hp, prefix_changes sub hp]
  · intro x _ y _ eq
    exact congrArg Prod.fst eq

/-- The signed boundary descriptions recover every cell in the original
finite region on the ranked grid. -/
theorem decode_encode {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n) :
    decode n (encode n U) = U := by
  ext p
  rw [decode, Finset.mem_filter]
  constructor
  · rintro ⟨hp, sum⟩
    rw [encoded_prefix sub hp] at sum
    by_contra absent
    simp [bit, absent] at sum
  · intro mem
    have hp := sub mem
    exact ⟨hp, by rw [encoded_prefix sub hp]; simp [bit, mem]⟩

end Lax610153Proofs
