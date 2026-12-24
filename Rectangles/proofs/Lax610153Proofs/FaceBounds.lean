import Lax610153Proofs.CutCorners
import Lax610153Proofs.BalanceIntervals
import Lax610153Proofs.ArcCornerCount
import Lax610153.DiskFaces
import Lax610153.Corridors

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree Lax610153.GridNetwork
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells Lax610153.Winding
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.Guides

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
  {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
open Lax610153.Shortcuts Lax610153.Detours

variable {A : Family n} {l m : ℕ} {x y : ℕ → Point} {p q : Point} {Z : Region}
open Lax610153.Drawing Lax610153.PreparedShells
variable {r s : Point} {U D H E : Family n} {K : Region}
open Lax610153.DiskFaces Lax610153.BoundaryRays Lax610153.Corridors
variable {J : Finset Region}

theorem face_bounds (reg : IsRegion P) (cut : arc p q m K) (ne : p ≠ q)
    (inside : K ⊆ P) (fa : Faces P K p q J) :
    (∑ C ∈ J, sides C) ≤ 4 * (sides P + (m+1)) * (sides P + (m+1)) ∧
    (∀ C ∈ J, sides C ≤ sides P + 2*(m+1)) ∧
    (balanced P p q → 32 * (m+1) < sides P → ∀ C ∈ J, sides C < sides P) := by
  obtain ⟨l,le,x,axis,simple,start,finish,eq⟩ := cut
  have pos : 0 < l := Nat.pos_of_ne_zero fun zero =>
    ne (start.symm.trans ((congrArg x zero.symm).trans finish))
  have hit : p ∈ trace l x := ⟨0,pos,by rw [start]; exact Set.left_mem_uIcc⟩
  rw [Set.insert_eq_of_mem hit] at eq
  subst K
  have child (C : Region) (hc : C ∈ J) := (fa.disks C hc).1
  have cornersOld (C : Region) (hc : C ∈ J) :=
    cut_corners reg (child C hc) (fa.sub C hc) isClosed_frontier Set.Subset.rfl
      axis simple inside (fa.front C hc)
  refine ⟨?_,?_,?_⟩
  · have bound := arc_partition_cost (x := x) (l := l) reg J child fa.apart
      (fun C hc z hz => (cornersOld C hc z hz).imp_right And.left)
    exact bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega))
  · intro C hc
    have cost := arc_corner_balance (child C hc) reg (cornersOld C hc)
      (fun _ => 0) ∅ 0 (by simp) (by simp)
    omega
  · intro bal large C hc
    obtain ⟨A,B,t,L,H,a,b,both,meet,ac,bc,manyL,manyH,goneL,goneH⟩ := balance_intervals bal
    have part := fa.inheritSide A B a b both meet ac bc C hc
    rcases part with left | right
    · have old : A ⊆ frontier P := both ▸ Set.subset_union_left
      have corn := cut_corners reg (child C hc) (fa.sub C hc) a old axis simple inside left
      have cost := arc_corner_count (child C hc) reg corn t L manyL goneL
      omega
    · have old : B ⊆ frontier P := both ▸ Set.subset_union_right
      have corn := cut_corners reg (child C hc) (fa.sub C hc) b old axis simple inside right
      have cost := arc_corner_count (child C hc) reg corn t H manyH goneH
      omega

/-- Boundary complexity arithmetic, independent of topology. The cap
is 256 times N, with room for the seven-link corridor below 224 N. -/
theorem face_cost {a b m N : ℕ} (pos : 1 ≤ N) (small : a ≤ 256*N)
    (short : m+1 ≤ 7*N) (cost : b ≤ 4*(a+(m+1))*(a+(m+1))) :
    a+b ≤ 300000*N^2 := by
  have sum : a+(m+1) ≤ 263*N := by omega
  have step := cost.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 sum) sum)
  have first : N ≤ N^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  have eq : 4*(263*N)*(263*N) = 276676*N^2 := by ring
  omega

theorem middle_budget (k : ℕ) (pos : 0 < k) : (k+3)^2+1 ≤ 300000*k^4 := by
  have a : k + 3 ≤ 4*k := by omega
  have b := Nat.pow_le_pow_left a 2
  have c : k^2 ≤ k^4 := Nat.pow_le_pow_right pos (by decide)
  have d : 1 ≤ k^4 := Nat.one_le_pow _ _ pos
  rw [mul_pow] at b
  omega

end Lax610153Proofs
