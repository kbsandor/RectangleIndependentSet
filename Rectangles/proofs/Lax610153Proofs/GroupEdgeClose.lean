import Lax610153Proofs.GroupRim
import Lax610153Proofs.GroupTerminal
import Lax610153Proofs.GroupState
import Lax610153Proofs.EntryPath

/-!
# Terminal grafting for the grouped overlay
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.GroupSweep Lax610153.SegmentTrees
open scoped Classical

private theorem swept_restrict {ι : Type} {S : ι → Segment} {V W : Finset ι}
    {k d : ℕ} {Z : Region} (sweep : Swept S V k d Z) (sub : W ⊆ V) :
    Swept S W k d Z := by
  obtain ⟨U, shape, chain, events, charges⟩ := sweep.sweep
  refine ⟨sweep.shape, sweep.price, U, shape, chain, events, ?_⟩
  intro R hR
  obtain ⟨E, count, safe⟩ := charges R hR
  exact ⟨E, count, fun i hi => safe i (sub hi)⟩

private theorem grouped_terminal_width {k L p : ℕ} (hk : 1 ≤ k) (room : 8*k^2 ≤ L)
    (pBound : p ≤ 10*L^2) :
    192*(p + 2*(2*(p+k)^2 + 8*(k*L + 8*(k+1)^2))^2 + 1)^2 ≤ 10^100*(L^2)^8 := by
  let G := L^2
  have kL : k ≤ L := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
    ((by omega : k^2 ≤ 8*k^2).trans room)
  have Lpos : 1 ≤ L := hk.trans kL
  have Gpos : 1 ≤ G := Nat.pow_pos (show 0 < L from Lpos)
  have kG : k ≤ G := kL.trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
  have Gsq : G ≤ G^2 := Nat.le_self_pow (by decide) G
  have Gfour : G ≤ G^4 := Nat.le_self_pow (by decide) G
  have GfourPos : 1 ≤ G^4 := Nat.pow_pos (show 0 < G from Gpos)
  have kMul : k*L ≤ G := by
    simpa only [G, pow_two] using Nat.mul_le_mul_right L kL
  have kSq : (k+1)^2 ≤ 4*G := by
    calc
      _ ≤ (2*L)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by dsimp only [G]; ring
  have eBound : k*L + 8*(k+1)^2 ≤ 33*G := by omega
  have uBound : 2*(p+k)^2 ≤ 242*G^2 := by
    change p ≤ 10*G at pBound
    calc
      _ ≤ 2*(11*G)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have inner : 2*(p+k)^2 + 8*(k*L + 8*(k+1)^2) ≤ 506*G^2 := by omega
  have corrected : 2*(2*(p+k)^2 + 8*(k*L + 8*(k+1)^2))^2 ≤ 512072*G^4 := by
    calc
      _ ≤ 2*(506*G^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inner 2)
      _ = _ := by ring
  change p ≤ 10*G at pBound
  have outer : p + 2*(2*(p+k)^2 + 8*(k*L + 8*(k+1)^2))^2 + 1 ≤ 600000*G^4 := by
    omega
  calc
    _ ≤ 192*(600000*G^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left outer 2)
    _ = (192*600000^2)*G^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Close the current overlay with the final group rim splits and the
loss-free terminal corrections in each entry. -/
theorem group_close {ι : Type} {B : Box ℝ} {S : ι → Segment} {V : Finset ι}
    {k L a : ℕ} {F : Finset Region} (size : proper B) (hk : 1 ≤ k) (room : 8*k^2 ≤ L)
    (input : Free S V B) (cur : CurrentGroups B S V (L^2) F a)
    (pack : Packed B S V k L F) :
    isolates S V (boxSet B) (10^100*(L^2)^8) := by
  obtain ⟨H, _, M, state⟩ := cur
  have enlarged : 8*k^2 ≤ L^2 := room.trans (Nat.le_self_pow (by decide) L)
  refine isolate_graft state.tree state.located ?_
  intro P hP
  obtain ⟨reg, cost, few, limit, _⟩ := state.leaves P hP
  obtain ⟨U, rim, fits, data⟩ :=
    group_rim_of_proper pack size hk enlarged reg (tree_leaf_subset state.tree hP)
      cost few (M := M) state.mark limit
  let VP := V.filter fun i => points (S i) ⊆ interior P
  change isolates S VP P _
  refine isolate_graft rim (fun i hi => fits i (Finset.mem_filter.mp hi).1
    (Finset.mem_filter.mp hi).2) ?_
  intro R hR
  obtain ⟨regR, costR, Q, hQ, sub, _⟩ := data R hR
  let VR := VP.filter fun i => points (S i) ⊆ interior R
  change isolates S VR R _
  have vrSub : VR ⊆ V := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have inR (i : ι) (hi : i ∈ VR) : points (S i) ⊆ interior R := (Finset.mem_filter.mp hi).2
  exact widen_isolation
    (group_terminal (swept_restrict (pack.sweep Q hQ) vrSub) sub regR
      (free_subset input vrSub) inR)
    (grouped_terminal_width hk room costR)

end Lax610153Proofs
