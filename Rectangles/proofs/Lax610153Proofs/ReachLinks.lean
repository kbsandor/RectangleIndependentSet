import Lax610153.Guides
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.LinkChains

/-- The point sequence of a concatenation, with shared joint at index `k`. -/
def joinChain (k : ℕ) (x y : ℕ → Point) (i : ℕ) : Point :=
  if i ≤ k then x i else y (i-k)

theorem join_chain_left {k i : ℕ} {x y : ℕ → Point} (before : i ≤ k) :
    joinChain k x y i = x i := by simp [joinChain,before]

theorem join_chain_right {k i : ℕ} {x y : ℕ → Point} (joint : x k = y 0) (after : k ≤ i) :
    joinChain k x y i = y (i-k) := by
  rcases after.eq_or_lt with same | later
  · subst i
    simpa [joinChain] using joint
  · simp [joinChain,later.not_ge]

/-- Concatenation retains the axis alignment and all the link
containments, including the link starting at the shared joint. -/
theorem chain_join {P : Region} {k l : ℕ} {x y : ℕ → Point}
    (left : axisChain P k x) (right : axisChain P l y) (joint : x k = y 0) :
    axisChain P (k+l) (joinChain k x y) := by
  intro i hi
  by_cases before : i < k
  · rw [join_chain_left before.le,join_chain_left (show i+1 ≤ k by omega)]
    exact left i before
  · have atLeast : k ≤ i := le_of_not_gt before
    rw [join_chain_right joint atLeast,join_chain_right joint (by omega),
      show i+1-k = i-k+1 by omega]
    exact right (i-k) (by omega)

/-- The trace of a concatenation is the union of its two traces. -/
theorem chain_join_trace {k l : ℕ} {x y : ℕ → Point} (joint : x k = y 0) :
    trace (k+l) (joinChain k x y) = trace k x ∪ trace l y := by
  ext p
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases before : i < k
    · rw [join_chain_left before.le,join_chain_left (show i+1 ≤ k by omega)] at hp
      exact Or.inl ⟨i,before,hp⟩
    · have after : k ≤ i := le_of_not_gt before
      rw [join_chain_right joint after,join_chain_right joint (by omega),
        show i+1-k = i-k+1 by omega] at hp
      exact Or.inr ⟨i-k,by omega,hp⟩
  · rintro (⟨i,hi,hp⟩ | ⟨j,hj,hp⟩)
    · refine ⟨i,by omega,?_⟩
      rwa [join_chain_left hi.le,join_chain_left (show i+1 ≤ k by omega)]
    · refine ⟨k+j,by omega,?_⟩
      rwa [join_chain_right joint (show k ≤ k+j by omega),
        join_chain_right joint (show k ≤ k+j+1 by omega),
        show k+j-k = j by omega,show k+j+1-k = j+1 by omega]

theorem reaches_trans {P : Region} {a b c : Point} {m n : ℕ}
    (u : reaches P m a b) (v : reaches P n b c) : reaches P (m+n) a c := by
  obtain ⟨k,hk,x,left,start,out⟩ := u
  obtain ⟨l,hl,y,right,into,finish⟩ := v
  have joint : x k = y 0 := out.trans into.symm
  refine ⟨k+l,Nat.add_le_add hk hl,joinChain k x y,chain_join left right joint,?_,?_⟩
  · exact (join_chain_left (Nat.zero_le k)).trans start
  · rw [join_chain_right joint (Nat.le_add_right k l),show k+l-k = l by omega]
    exact finish

theorem reaches_symm {P : Region} {a b : Point} {m : ℕ}
    (u : reaches P m a b) : reaches P m b a := by
  obtain ⟨k,hk,x,path,start,finish⟩ := u
  let rev (i : ℕ) := x (k-i)
  refine ⟨k,hk,rev,?_,by simpa [rev] using finish,by simpa [rev] using start⟩
  intro i hi
  have before : k-(i+1) < k := by omega
  obtain ⟨axis,inside⟩ := path (k-(i+1)) before
  have index : k-(i+1)+1 = k-i := by omega
  rw [index] at axis inside
  refine ⟨axis.imp Eq.symm Eq.symm,?_⟩
  change Set.uIcc (x (k-i)) (x (k-(i+1))) ⊆ P
  rw [Set.uIcc_comm]
  exact inside

/-- Any two points in a closed box have a route with at most two links
in that box. Degenerate coordinates cause no problem. -/
theorem reaches_box {P : Region} {B : Box ℝ} {a b : Point}
    (sub : boxSet B ⊆ P) (ha : a ∈ boxSet B) (hb : b ∈ boxSet B) : reaches P 2 a b := by
  let c : Point := (b.1,a.2)
  have hc : c ∈ boxSet B := ⟨hb.1,ha.2⟩
  have route {x y : Point} (hx : x ∈ boxSet B) (hy : y ∈ boxSet B) :
      Set.uIcc x y ⊆ P := by
    intro z hz
    rw [Set.uIcc_prod_eq] at hz
    exact sub ⟨Set.uIcc_subset_Icc hx.1 hy.1 hz.1,Set.uIcc_subset_Icc hx.2 hy.2 hz.2⟩
  let points (i : ℕ) := if i = 0 then a else if i = 1 then c else b
  refine ⟨2,le_rfl,points,?_,rfl,rfl⟩
  intro i hi
  have index : i = 0 ∨ i = 1 := by omega
  rcases index with rfl | rfl
  · exact ⟨Or.inr rfl,route ha hc⟩
  · exact ⟨Or.inl rfl,route hc hb⟩

theorem reaches_mono {P : Region} {a b : Point} {m n : ℕ}
    (u : reaches P m a b) (le : m ≤ n) : reaches P n a b := by
  obtain ⟨k,hk,x,path,start,finish⟩ := u
  exact ⟨k,hk.trans le,x,path,start,finish⟩

end Lax610153Proofs
