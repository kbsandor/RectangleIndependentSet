import Lax610153Proofs.GroupedVersion
import Lax610153Proofs.StripTileOrder
import Lax610153Proofs.GroupEdgePrefix
import Lax610153Proofs.OverlaySurvivors
import Lax610153Proofs.InitialSlab
import Lax610153Proofs.EntryPath
import Lax610153Proofs.FastLiftParameters
import Lax610153.GroupSweep

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Groups Lax610153.Strips Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Spines Lax610153.Combs Lax610153.SweepCharges Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.PlanarBags Lax610153.Extensions
open scoped Classical

open Lax610153.GroupSweep Lax610153.Levels Lax610153.RowAccounting Lax610153.SegmentTrees
variable {B : Cell} {A : Source B} {m s d r K : ℕ} {b : Record A m s}
variable {X : Sheet m s} {v : Fin m} {ι : Type} {S : ι → Segment} {V : Finset ι}

private theorem sweep_cap {z n : ℕ} (h : n ≤ z) (big : 4096 ≤ z) :
    512*n^2 ≤ z^3 ∧ 506*n ≤ z^3 := by
  constructor
  · rw [pow_succ' z 2]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h _)
  · rw [pow_succ' z 2]
    exact Nat.mul_le_mul (by omega) (h.trans (Nat.le_self_pow (by decide) _))

/-- One cap controls both prefix complexity and the price per unit
of threshold, allowing the same tiling to be used at the last visit. -/
def sweepLimit (m s r : ℕ) := (r * (m*s*(base s)^m))^3

theorem sweep_caps (hm : 4 ≤ m) (hs : 4 ≤ s) (hr : 4096 ≤ r) :
    let n := (r+s+1)*(base s)^m
    512*n^2 ≤ sweepLimit m s r ∧ 506*n ≤ sweepLimit m s r := by
  have p : 1 ≤ (base s)^m := by
    have sp : 0 < s := by omega
    exact pow_pos (Nat.mul_pos (by decide) (pow_pos sp _)) _
  have big : 1 ≤ m*s*(base s)^m := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ m)
    (by omega : 1 ≤ s)) p
  have bound : r+s+1 ≤ r * (m*s) := by
    have x : s ≤ r*s := Nat.le_mul_of_pos_left _ (by omega)
    have y : r ≤ r*s := Nat.le_mul_of_pos_right _ (by omega)
    have z := Nat.mul_le_mul_right (r*s) hm
    rw [Nat.mul_left_comm r m s]
    omega
  apply sweep_cap
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  · exact hr.trans (Nat.le_mul_of_pos_right _ big)

private theorem prefix_price {p k w : ℕ} (pos : 1 ≤ d) (terms : 506*(p+k) ≤ w) :
    2*k + (168*(d+2)*p + 168*(d+2)*k) ≤ w*d := by
  have h : 168*(d+2) ≤ 504*d := by omega
  rw [← Nat.mul_add]
  have low : 2*k ≤ 2*d*(p+k) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ pos))
  calc
    _ ≤ 2*d*(p+k) + 504*d*(p+k) :=
        Nat.add_le_add low (Nat.mul_le_mul_right _ h)
    _ = 506*(p+k)*d := by ring
    _ ≤ _ := Nat.mul_le_mul_right d terms

theorem as_swept (hm : 4 ≤ m) (hs : 4 ≤ s) (hd : 1 ≤ d) (hr : 4096 ≤ r)
    {k : Level S B m s} (h : presents k.book X) (v : Fin m) (price : limits S k.q.free k.A d)
    (input : Free S V B) {tiles g : Finset Region} (size : g.card ≤ r) (sub : g ⊆ tiles)
    (origin : ∀ T, T ∈ tiles ↔
      ∃ i ∈ members X v, ∃ x ∈ interior (zone k.A i), component (zone k.A i) x = T)
    (reg : ∀ T ∈ tiles, IsRegion T) (apart : (tiles : Set Region).PairwiseDisjoint interior)
    {J : Finset Rod}
    (charges : ∀ W : Finset Region, W ⊆ tiles → ∀ i ∈ members X v,
      ∀ x ∈ interior (zone k.A i), ∀ t : ℝ,
        ∃ L : Finset Rod, L.card ≤ 2 * ((s+1) * (base s)^m) ∧
          ∀ j ∉ J, j ∉ L → protectedAt k.book X v j →
            respects j.bar (stripGroupPrefix W (component (zone k.A i) x) (portion k.A i t)))
    (live : ∀ i ∈ V, (∃ j ∈ k.q.free, S j = S i) ∨
      ∃ j ∉ J, protectedAt k.book X v j ∧ j.bar = S i) :
    Swept S V (sweepLimit m s r) d (tileUnion g) := by
  let ord : ↥g ≃ Fin g.card := Fintype.equivFinOfCardEq (by simp)
  have sp : 0 < s := by omega
  have actual := fun T (ht : T ∈ g) => (origin T).mp (sub ht)
  obtain ⟨i,own,chain,Z,count,read⟩ := strip_group_ordered_events sp h sub ord origin reg apart
  let R := fun a t => stripGroupPrefix (groupBefore ord a) a.val (portion k.A (i a) t)
  let U := {P | ∃ a t, R a t = P}
  obtain ⟨shape,cost⟩ := strip_group_sides sp h g actual
  obtain ⟨cap,charge⟩ := sweep_caps hm hs hr
  refine ⟨shape,cost.trans (le_trans ?_ cap),U,?_,?_,⟨Z,count,?_⟩,?_⟩
  · gcongr; omega
  · rintro _ ⟨a,t,rfl⟩
    obtain ⟨ok,num⟩ := strip_group_prefix_sides sp h (groupBefore_subset ord a)
      actual (own a).1 a.property t
    refine ⟨ok,?_,num.trans (le_trans ?_ cap)⟩
    · rintro p (past | act)
      · obtain ⟨T,hT,hp⟩ := Set.mem_iUnion₂.mp past
        exact Set.mem_iUnion₂.mpr ⟨T,groupBefore_subset ord a hT,hp⟩
      · exact Set.mem_iUnion₂.mpr ⟨a.val,a.property,
          closure_minimal (Set.inter_subset_left.trans interior_subset)
            (region_isClosed (reg _ (sub a.property))) act⟩
    · gcongr
  · rintro _ ⟨a,t,rfl⟩ _ ⟨b,u,rfl⟩
    exact chain a b t u
  · intro p hp x y
    obtain ⟨a,t,_,on⟩ := read p hp x y
    exact ⟨_,⟨a,t,rfl⟩,on⟩
  rintro _ ⟨a,t,rfl⟩
  obtain ⟨hi,x,hx,eq⟩ := own a
  have small := groupBefore_subset ord a
  have subset := Finset.insert_subset_iff.mpr ⟨a.property,small⟩
  obtain ⟨L,num,assigned⟩ := charges _ (small.trans sub) _ hi x hx t
  rw [eq] at assigned
  obtain ⟨D,_,fee,free⟩ := strip_group_prefix_free sp h price
    (fun Z hZ => actual Z (subset hZ)) hi t
  let W := L.image Rod.bar ∪ D.image S
  refine ⟨V.filter (fun j => S j ∈ W), (original_charges input W).trans ?_,?_⟩
  · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
      (Finset.card_image_le.trans num) (Finset.card_image_le.trans fee)).trans ?_)
    rw [Nat.mul_assoc (168*(d+2))]
    refine prefix_price hd (le_trans ?_ charge)
    rw [← Nat.add_mul]
    have le := (groupBefore_succ_card ord a).trans size
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  intro j hj good
  have ok : S j ∉ W := fun mem => good (Finset.mem_filter.mpr ⟨hj,mem⟩)
  rcases live j hj with ⟨i,hi,eq⟩ | ⟨z,hz,hp,eq⟩
  · rw [← eq]
    exact free i hi (fun hit => ok (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hit,eq⟩)))
  · rw [← eq]
    exact assigned z hz (fun hit => ok (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,hit,eq⟩))) hp

end Lax610153Proofs
