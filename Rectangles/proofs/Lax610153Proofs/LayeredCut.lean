import Lax610153Proofs.BagBalance
import Lax610153Proofs.BagBalanceSplit
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

/-! Two sparse layers around a median level and the part of one
centroid bag strictly between them form a separator for the selected
vertices. Levels outside the selected set retain their original values. -/
namespace Lax610153Proofs
open Finset Lax610153.PlanarBags
open scoped Classical

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
private theorem level_median (V : Finset α) (ne : V.Nonempty) (L : α → ℕ) :
    ∃ m, 2 * (V.filter (fun x => L x < m)).card ≤ V.card ∧
      2 * (V.filter (fun x => m < L x)).card ≤ V.card ∧ ∃ x ∈ V, L x ≤ m := by
  let P := fun i => V.card ≤ 2 * (V.filter (fun x => L x ≤ i)).card
  have ex : ∃ i, P i := by
    refine ⟨V.sup L,?_⟩
    have same : V.filter (fun x => L x ≤ V.sup L) = V :=
      filter_true_of_mem fun _ hx => le_sup hx
    unfold P
    rw [same]
    omega
  let m := Nat.find ex
  have med : V.card ≤ 2 * (V.filter (fun x => L x ≤ m)).card := Nat.find_spec ex
  refine ⟨m,?_,?_,?_⟩
  · by_cases h : m = 0
    · simp [h]
    have less : ¬ P (m-1) := Nat.find_min ex (by change m-1 < m; omega)
    unfold P at less
    rw [show V.filter (fun x => L x < m) = V.filter (fun x => L x ≤ m-1) from
      filter_congr (fun x _ => by omega)]
    omega
  · have sum := card_filter_add_card_filter_not (s := V) (fun x => L x ≤ m)
    simp only [not_le] at sum
    omega
  · have pos := card_pos.mpr ne
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (V.filter (fun x => L x ≤ m)).card by omega)
    exact ⟨x,mem_filter.mp hx⟩

omit [DecidableEq α] in
private theorem low_layer (V : Finset α) (L : α → ℕ) (i : ℕ) :
    ∃ j ∈ Icc i (i + Nat.sqrt V.card), (V.filter (fun x => L x = j)).card ≤ Nat.sqrt V.card := by
  let k := Nat.sqrt V.card
  have bound : V.card < (Icc i (i+k)).card * (k+1) := by
    rw [Nat.card_Icc,show i+k+1-i = k+1 by omega]
    simpa only [sq] using Nat.lt_succ_sqrt' V.card
  obtain ⟨j,mem,small⟩ := exists_card_fiber_lt_of_card_lt_mul (f := L) bound
  exact ⟨j,mem,Nat.le_of_lt_succ small⟩

/-- Restrict a balanced bag to at most twice the integer square root
of the selected vertex count in breadth-first layers. -/
theorem layered_balanced_cut {N : Type} [Finite N] {G : SimpleGraph α}
    {T : SimpleGraph N} {bag : N → Finset α}
    (dec : RimTreeDecomposition G T bag) (cover : ∀ x, ∃ z, x ∈ bag z)
    (level : α → ℕ) (jump : ∀ x y, G.Adj x y → level x ≤ level y + 1)
    (width : ∀ t (I : Finset ℕ), ((bag t).filter (fun x => level x ∈ I)).card ≤ 3 * I.card)
    (V : Finset α) (ne : V.Nonempty) : Nonempty (BalancedCut G 8 V) := by
  obtain ⟨z,half⟩ := bag_balance dec cover V ne
  let k := Nat.sqrt V.card
  let L := fun x => level x + k
  obtain ⟨m,low,high,x0,_,hx0⟩ := level_median V ne L
  have bottom : k ≤ m := (Nat.le_add_left _ _).trans hx0
  obtain ⟨l,hl,cl⟩ := low_layer V L (m-k)
  obtain ⟨u,hu,cu⟩ := low_layer V L (m+1)
  rw [mem_Icc] at hl hu
  change m-k ≤ l ∧ l ≤ m-k+k at hl
  change m+1 ≤ u ∧ u ≤ m+1+k at hu
  let I := Ioo l u
  have mid : I.card ≤ 2*k := by
    unfold I
    rw [Nat.card_Ioo]
    omega
  have bagCost : ((bag z).filter (fun x => L x ∈ I)).card ≤ 3 * I.card := by
    let J := I.image (fun i => i-k)
    refine (card_le_card (t := (bag z).filter (fun x => level x ∈ J)) ?_).trans
      ((width z J).trans (Nat.mul_le_mul_left 3 card_image_le))
    intro x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,mem_image.mpr ⟨L x,hit,Nat.add_sub_cancel _ _⟩⟩
  let D := V.filter fun x => L x = l ∨ L x = u ∨ (L x ∈ I ∧ x ∈ bag z)
  have cost : (D.card : ℝ) ≤ 8 * √(V.card : ℝ) := by
    have sub : D ⊆ ((V.filter (fun x => L x = l)) ∪ (V.filter (fun x => L x = u))) ∪
        ((bag z).filter (fun x => L x ∈ I)) := by
      intro x hx
      obtain ⟨mem,hit⟩ := mem_filter.mp hx
      simp only [mem_union,mem_filter]
      tauto
    have num := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add cl cu)) bagCost))
    have bd : D.card ≤ 8 * k := by change _ ≤ k+k+3*I.card at num; omega
    calc
      _ ≤ 8 * (k:ℝ) := by exact_mod_cast bd
      _ ≤ _ := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)
  let step := fun x y => x ∈ V \ D ∧ y ∈ V \ D ∧ G.Adj x y
  have avoids {x} (hx : x ∈ V \ D) :
      L x ≠ l ∧ L x ≠ u ∧ (L x ∈ I → x ∈ V \ bag z) := by
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
    have out : ¬ (L x = l ∨ L x = u ∨ (L x ∈ I ∧ x ∈ bag z)) :=
      fun h => miss (mem_filter.mpr ⟨mem,h⟩)
    refine ⟨fun e => out (.inl e),fun e => out (.inr (.inl e)),fun al =>
      mem_sdiff.mpr ⟨mem,fun e => out (.inr (.inr ⟨al,e⟩))⟩⟩
  have localStep {x y} (e : step x y) :
      (L x < l ↔ L y < l) ∧ (u < L x ↔ u < L y) := by
    obtain ⟨sx,sy,adj⟩ := e
    obtain ⟨a,b,_⟩ := avoids sx
    obtain ⟨c,d,_⟩ := avoids sy
    have xy : L x ≤ L y + 1 := by unfold L; have := jump x y adj; omega
    have yx : L y ≤ L x + 1 := by unfold L; have := jump y x adj.symm; omega
    omega
  have same {x y} (path : Relation.ReflTransGen step x y) :
      (L x < l ↔ L y < l) ∧ (u < L x ↔ u < L y) := by
    induction path with
    | refl => exact ⟨Iff.rfl,Iff.rfl⟩
    | tail _ e ih => exact ⟨ih.1.trans (localStep e).1, ih.2.trans (localStep e).2⟩
  apply balanced_cut_of_half (filter_subset _ _) cost
  intro x hx
  by_cases left : L x < l
  · refine (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans low
    intro y hy
    obtain ⟨mem,path⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_sdiff.mp mem).1,lt_of_lt_of_le ((same path).1.mp left) (by omega)⟩
  by_cases right : u < L x
  · refine (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans high
    intro y hy
    obtain ⟨mem,path⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_sdiff.mp mem).1,lt_of_le_of_lt (by omega) ((same path).2.mp right)⟩
  have center {y} (mem : y ∈ V \ D) (path : Relation.ReflTransGen step x y) :
      y ∈ V \ bag z := by
    obtain ⟨a,b,ok⟩ := avoids mem
    obtain ⟨c,d⟩ := same path
    exact ok (mem_Ioo.mpr (by omega))
  refine (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans (half x (center hx .refl))
  intro y hy
  obtain ⟨mem,path⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨center mem path,?_⟩
  change Relation.ReflTransGen step x y at path
  clear hy mem
  induction path with
  | refl => exact .refl
  | tail p e ih => exact ih.tail ⟨center e.1 p, center e.2.1 (p.tail e), e.2.2⟩

end Lax610153Proofs
