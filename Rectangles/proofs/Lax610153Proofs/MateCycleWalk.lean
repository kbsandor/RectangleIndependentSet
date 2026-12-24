import Lax610153Proofs.MateWalk
import Lax610153.CyclicStrip
import Mathlib.Data.Nat.ModEq

namespace Lax610153Proofs.MateCycleWalk
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.CyclicStrip
open Lax610153Proofs.MateWalk
open scoped Classical

private theorem indices_append (E : System) (a : ℕ → Tick) (l r : ℕ) :
    (indices E a (l+r)).card ≤ (indices E a l).card +
      (indices E (fun i => a (l+i)) r).card := by
  let A := indices E a l
  let B := indices E (fun i => a (l+i)) r
  have sub : indices E a (l+r) ⊆ A ∪ B.image (fun i => l+i) := by
    intro k hk
    simp only [indices,Finset.mem_filter,Finset.mem_range] at hk
    by_cases left : k < l
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr left,hk.2⟩)
    · apply Finset.mem_union_right
      have eq : l+(k-l) = k := by omega
      apply Finset.mem_image.mpr
      refine ⟨k-l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,eq⟩
      simpa only [Lax610153.Availability.newAt,← Nat.add_assoc,eq] using hk.2
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

private theorem reversed_successor {l i j : ℕ} (hi : i < l)
    (hj : (i + 1) % l = j) : (l - 1 - j + 1) % l = l - 1 - i := by
  rcases (Nat.succ_le_of_lt hi).lt_or_eq with lt | eq
  · rw [Nat.mod_eq_of_lt lt] at hj
    rw [show l - 1 - j + 1 = l - 1 - i by omega, Nat.mod_eq_of_lt (by omega)]
  · change i + 1 = l at eq
    rw [eq, Nat.mod_self] at hj
    rw [show l - 1 - j + 1 = l by omega, Nat.mod_self]
    omega

private theorem row_opposite {s : ℕ} {C : Cycle s} (reg : Regular C)
    {i j : ℕ} (hi : i < C.len) (hj : j < C.len) {x y : Tick}
    (hx : x ∈ C.base) (hy : y ∈ C.base) :
    C.row i x ≠ other (C.row j y) := by
  intro eq
  have pos := congrArg Prod.fst eq
  change (C.row i x).1 = (C.row j y).1 at pos
  obtain ⟨rfl,rfl⟩ := reg.unique i hi j hj x hx y hy pos
  have bad : (C.row i x).2 = !(C.row i x).2 := congrArg Prod.snd eq
  have no (b : Bool) : b ≠ !b := by cases b <;> decide
  exact no _ bad

/-- Each circuit walk of length no more than one traversal uses at most
one closing edge, in either orientation. -/
theorem short_cycle_bound {s c n : ℕ} {C : Cycle s} (reg : Regular C)
    {P E : System}
    (internal : ∀ x ∈ C.base, ∀ i, i+1 < C.len →
      P (C.row i x) (other (C.row (i+1) x)))
    (pair : Paired P) (bound : atMost P E c)
    {a : ℕ → Tick} (len : n ≤ C.len) (walk : follows (edges C C.base) n a) :
    (indices E a n).card ≤ 2*c+1 := by
  classical
  let tag (k : ℕ) (d : Bool) (i : ℕ) (x y : Tick) :=
    i < C.len ∧ x ∈ C.base ∧ y ∈ C.base ∧
    advance C x i y ((i+1) % C.len) ∧
    if d then a k = C.row i x ∧ a (k+1) = C.row ((i+1) % C.len) y
    else a k = other (C.row ((i+1) % C.len) y) ∧ a (k+1) = other (C.row i x)
  have index {i j : ℕ} {x y : Tick} (step : advance C x i y j) : (i+1) % C.len = j := by
    rcases step with ⟨lt,_,eq⟩ | ⟨eq,_,last⟩
    · exact (Nat.mod_eq_of_lt lt).trans eq.symm
    · exact (congrArg (· % C.len) eq).trans ((Nat.mod_self _).trans last.symm)
  have each (k : ℕ) (hk : k < n) : ∃ d i x y, tag k d i x y := by
    rcases walk k hk with h | h
    · obtain ⟨x,hx,i,hi,y,hy,j,hj,step,start,stop⟩ := h
      have eq := index step
      exact ⟨true,i,x,y,hi,hx,hy,eq.symm ▸ step,start.symm,
        eq.symm ▸ (other_injective stop).symm⟩
    · obtain ⟨x,hx,i,hi,y,hy,j,hj,step,start,stop⟩ := h
      have eq := index step
      exact ⟨false,i,x,y,hi,hx,hy,eq.symm ▸ step,eq.symm ▸ stop.symm,
        ((congrArg other start).trans (other_other _)).symm⟩
  choose! d i x y spec using each
  let rank (k : ℕ) := if d k then i k else C.len-1-i k
  have adjacent (k : ℕ) (hk : k+1 < n) :
      d (k+1) = d k ∧ rank (k+1) = (rank k+1) % C.len := by
    obtain ⟨hi,hx,hy,_,first⟩ := spec k (by omega)
    obtain ⟨hi',hx',hy',_,last⟩ := spec (k+1) hk
    have next := Nat.mod_lt (i k+1) reg.positive
    have next' := Nat.mod_lt (i (k+1)+1) reg.positive
    cases d₀ : d k <;> cases d₁ : d (k+1) <;>
      simp only [rank,d₀,d₁,Bool.false_eq_true,if_false,if_true] at first last ⊢
    · have eq := other_injective (first.2.symm.trans last.1)
      have same := (reg.unique _ hi _ next' _ hx _ hy' (congrArg Prod.fst eq)).1
      exact ⟨trivial,(reversed_successor hi' same.symm).symm⟩
    · exact (row_opposite reg hi' hi hx' hx (last.1.symm.trans first.2)).elim
    · exact (row_opposite reg next next' hy hy' (first.2.symm.trans last.1)).elim
    · have eq := first.2.symm.trans last.1
      have same := (reg.unique _ next _ hi' _ hy _ hx' (congrArg Prod.fst eq)).1
      exact ⟨trivial,same.symm⟩
  have progression : ∀ k < n, d k = d 0 ∧ rank k = (rank 0+k) % C.len := by
    intro k
    induction k with
    | zero =>
      intro hn
      have small : rank 0 < C.len := by
        have hi := (spec 0 hn).1
        dsimp [rank]
        split <;> omega
      exact ⟨rfl,by rw [Nat.add_zero,Nat.mod_eq_of_lt small]⟩
    | succ k ih =>
      intro hk
      obtain ⟨sense,rk⟩ := adjacent k hk
      obtain ⟨old,rk'⟩ := ih (by omega)
      exact ⟨sense.trans old,by rw [rk,rk',Nat.mod_add_mod,Nat.add_assoc]⟩
  have unique {j k : ℕ} (hj : j < n) (hk : k < n) (same : i j = i k) : j = k := by
    suffices different : ∀ u v, u < v → v < n → i u = i v → False by
      rcases lt_trichotomy j k with lo | eq | hi
      · exact (different j k lo hk same).elim
      · exact eq
      · exact (different k j hi hj same.symm).elim
    intro u v uv inN eq
    obtain ⟨du,fu⟩ := progression u (uv.trans inN)
    obtain ⟨dv,fv⟩ := progression v inN
    have sameRank : rank u = rank v := by simp only [rank,du,dv,eq]
    have congruent : rank 0+u ≡ rank 0+v [MOD C.len] := fu.symm.trans (sameRank.trans fv)
    have dvd : C.len ∣ v-u :=
      (Nat.modEq_iff_dvd' uv.le).mp (Nat.ModEq.add_left_cancel' (rank 0) congruent)
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) dvd
    omega
  have old (k : ℕ) (hk : k < n) (interior : i k+1 < C.len) :
      P (a k) (other (a (k+1))) := by
    obtain ⟨_,hx,_,step,ends⟩ := spec k hk
    have eq : y k = x k := step.elim (fun h => h.2.1) (fun h => (interior.ne h.1).elim)
    have oldEdge := internal (x k) hx (i k) interior
    cases dd : d k <;>
      simp only [dd,Bool.false_eq_true,if_false,if_true,Nat.mod_eq_of_lt interior,eq] at ends
    · rw [ends.1,ends.2,other_other]
      exact pair.reverse _ _ oldEdge
    · rw [ends.1,ends.2]
      exact oldEdge
  by_cases closing : ∃ k < n, i k+1 = C.len
  · obtain ⟨j,hj,edge⟩ := closing
    have inside (k : ℕ) (hk : k < n) (ne : k ≠ j) : i k+1 < C.len := by
      have hi := (spec k hk).1
      by_contra! large
      exact ne (unique hk hj (by omega))
    have before : follows P j a := fun k hk => old k (hk.trans hj)
      (inside k (hk.trans hj) hk.ne)
    have after : follows P (n-(j+1)) (fun k => a (j+1+k)) := by
      intro k hk
      have hn : j+1+k < n := by omega
      exact old _ hn (inside _ hn (by omega))
    have mid : (indices E (fun k => a (j+k)) 1).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range 1)
    have head := (indices_append E a j 1).trans (Nat.add_le_add (bound _ _ before) mid)
    have total := indices_append E a (j+1) (n-(j+1))
    rw [show j+1+(n-(j+1)) = n by omega] at total
    exact total.trans ((Nat.add_le_add head (bound _ _ after)).trans (by omega))
  · have trace : follows P n a := by
      intro k hk
      have hi := (spec k hk).1
      have ne : i k+1 ≠ C.len := fun eq => closing ⟨k,hk,eq⟩
      exact old k hk (by omega)
    exact (bound _ _ trace).trans (by omega)

/-- A cyclic walk of at most s passes has at most s times the local
per-pass fresh-step bound. Freshness can vary along a circuit row. -/
theorem cycle_walk_bound {s c : ℕ} {C : Cycle s} (reg : Regular C)
    {P E : System}
    (internal : ∀ x ∈ C.base, ∀ i, i+1 < C.len →
      P (C.row i x) (other (C.row (i+1) x)))
    (pair : Paired P) (bound : atMost P E c) :
    ∀ n a, n ≤ s*C.len → follows (edges C C.base) n a →
      (indices E a n).card ≤ s*(2*c+1) := by
  have many : ∀ t n a, n ≤ t*C.len → follows (edges C C.base) n a →
      (indices E a n).card ≤ t*(2*c+1) := by
    intro t
    induction t with
    | zero =>
      intro n a hn _
      have eq : n = 0 := by simpa using hn
      simp [eq,indices]
    | succ t ih =>
      intro n a hn walk
      by_cases short : n ≤ C.len
      · exact (short_cycle_bound reg internal pair bound short walk).trans
          ((Nat.le_add_left _ _).trans_eq (Nat.succ_mul t (2*c+1)).symm)
      · have longer : C.len ≤ n := le_of_lt (lt_of_not_ge short)
        have start : follows (edges C C.base) C.len a :=
          fun i hi => walk i (hi.trans_le longer)
        let shifted (i : ℕ) := a (C.len+i)
        have finish : follows (edges C C.base) (n-C.len) shifted := by
          intro i hi
          exact walk (C.len+i) (by omega)
        have k : n-C.len ≤ t*C.len := by rw [Nat.succ_mul] at hn; omega
        have sum := indices_append E a C.len (n-C.len)
        rw [show C.len+(n-C.len) = n by omega] at sum
        exact sum.trans ((Nat.add_le_add (short_cycle_bound reg internal pair bound le_rfl start)
          (ih _ _ k finish)).trans_eq ((Nat.add_comm _ _).trans (Nat.succ_mul t (2*c+1)).symm))
  exact many s

end Lax610153Proofs.MateCycleWalk
