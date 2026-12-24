import Lax610153.FiniteBlocks
import Lax610153.RandomMate
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace Lax610153Proofs
open Lax610153.RandomMate

variable {β ι : Type} [Fintype β]

private theorem hit_quarter [DecidableEq β] (p : Pair β) :
    Fintype.card (β → Bool) ≤ 4 * (Finset.univ.filter (hit p)).card := by
  classical
  let S := Finset.univ.filter (hit p)
  let setEnds (f : β → Bool) := fun i =>
    if i = p.left then p.leftEnd else if i = p.right then p.rightEnd else f i
  have mem (f : β → Bool) : setEnds f ∈ S := by
    simp [S,hit,setEnds,p.distinct.symm]
  let encode (f : β → Bool) : ↥S × Bool × Bool :=
    (⟨setEnds f, mem f⟩, f p.left, f p.right)
  have inj : Function.Injective encode := by
    intro f g e
    have main : setEnds f = setEnds g := congrArg (fun x => x.1.val) e
    funext i
    by_cases l : i = p.left
    · subst i
      exact congrArg (fun x => x.2.1) e
    by_cases r : i = p.right
    · subst i
      exact congrArg (fun x => x.2.2) e
    simpa [setEnds,l,r] using congrFun main i
  have bound := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at bound
  rw [Nat.mul_comm 4]
  exact bound

/-- The same choices work for all incident pairs. Multiple pairs can
require the same end, or opposite ends of the same strip. -/
theorem random_mate (P : Finset ι) (e : ι → Pair β) :
    ∃ f : β → Bool, P.card ≤ 4 * (P.filter (fun i => hit (e i) f)).card := by
  classical
  have avg : (∑ _f : β → Bool, P.card) ≤
      ∑ f : β → Bool, 4 * (P.filter (fun i => hit (e i) f)).card := by
    calc
      _ = ∑ _i ∈ P, Fintype.card (β → Bool) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ P, 4 * (Finset.univ.filter (hit (e i))).card :=
        Finset.sum_le_sum fun i _ => hit_quarter (e i)
      _ = _ := by
        simp only [← Finset.mul_sum,Finset.card_filter]
        rw [Finset.sum_comm]
  obtain ⟨f,_,hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  exact ⟨f,hf⟩

theorem mate_round (P : Finset ι) (e : ι → Pair β) :
    ∃ f : β → Bool, 4 * (P.filter (fun i => ¬hit (e i) f)).card ≤ 3 * P.card := by
  obtain ⟨f,hf⟩ := random_mate P e
  have := Finset.card_filter_add_card_filter_not (s:=P) (fun i => hit (e i) f)
  exact ⟨f,by omega⟩

/-- The remaining pending pairs contribute at most 1/m of the initial
count. This applies independently of which strips each round produces. -/
theorem mate_rounds {p : ℕ → ℕ} (h : Contracts p) (m : ℕ) :
    m * p (rounds m) ≤ p 0 := by
  have half (i : ℕ) : 2 * p (i+3) ≤ p i := by
    have := h i
    have h₁ : 4 * p (i+2) ≤ 3 * p (i+1) := h (i+1)
    have h₂ : 4 * p (i+3) ≤ 3 * p (i+2) := h (i+2)
    omega
  have bound (j : ℕ) : 2^j * p (3*j) ≤ p 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.mul_succ 3 j,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half (3*j))).trans ih
  exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) m)).trans (bound _)

/-- Pending and discarded pairs, including at most v/m² discarded at
returns in each round. -/
theorem mate_loss {p lost : ℕ → ℕ} {m v : ℕ} (hm : 1 ≤ m)
    (h : Contracts p) (start : p 0 ≤ v) (loss : ∀ i, m^2 * lost i ≤ v) :
    m * (p (rounds m) + ∑ i ∈ Finset.range (rounds m), lost i) ≤ 4*v := by
  have small : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have sum : m^2 * (∑ i ∈ Finset.range (rounds m), lost i) ≤ 3*m*v := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => loss i)).trans ?_
    simpa [rounds] using Nat.mul_le_mul_right v (Nat.mul_le_mul_left 3 small)
  have costs : m * (∑ i ∈ Finset.range (rounds m), lost i) ≤ 3*v := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← Nat.mul_assoc, ← sq,show m * (3*v) = 3*m*v by ring]
    exact sum
  rw [Nat.mul_add]
  have := (mate_rounds h m).trans start
  omega


/-- Iterated contraction with a return step before each choice of ends.
The surviving pairs and their strip labels can depend on the current
pending set. The local loss premise is the sum of the finite cut bounds. -/
theorem contract_pending (A : Finset ι) {m : ℕ} (hm : 1 ≤ m)
    (survive : ℕ → Finset ι → Finset ι) (lost : ℕ → Finset ι → ℕ)
    (sub : ∀ i U, survive i U ⊆ U) (loss : ∀ i U, m^2 * lost i U ≤ U.card)
    (e : ℕ → Finset ι → ι → Pair β) :
    ∃ P : ℕ → Finset ι, P 0 = A ∧
      (∀ i, ∃ f : β → Bool, P (i+1) =
        (survive i (P i)).filter (fun j => ¬hit (e i (P i) j) f)) ∧
      Contracts (fun i => (P i).card) ∧ m * (P (rounds m)).card ≤ A.card ∧
      m * ((P (rounds m)).card + ∑ i ∈ Finset.range (rounds m), lost i (P i)) ≤
        4 * A.card := by
  classical
  choose f good using fun i U => mate_round (survive i U) (e i U)
  let P : ℕ → Finset ι := Nat.rec A (fun i U =>
    (survive i U).filter (fun j => ¬hit (e i U j) (f i U)))
  have decay : Contracts (fun i => (P i).card) :=
    fun i => (good i (P i)).trans (Nat.mul_le_mul_left 3 (Finset.card_le_card (sub i (P i))))
  have bound (i : ℕ) : (P i).card ≤ A.card := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have h : 4*(P (i+1)).card ≤ 3*(P i).card := decay i
      omega
  exact ⟨P,rfl,fun i => ⟨f i (P i),rfl⟩,decay,mate_rounds decay m,
    mate_loss (lost := fun i => lost i (P i)) hm decay (bound 0)
      (fun i => (loss i (P i)).trans (bound i))⟩

/-- The two endpoint omissions per link and all local contraction
losses together exclude at most six times the initial pair count
when summed over the versions. -/
theorem mate_version_loss {m v : ℕ} (hm : 1 ≤ m) (skips cost : Fin m → ℕ)
    (endpoints : ∑ i, skips i ≤ 2*v) (localCost : ∀ i, m * cost i ≤ 4*v) :
    ∑ i, (skips i + cost i) ≤ 6*v := by
  have total : ∑ i, cost i ≤ 4*v := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ => localCost i)).trans ?_
    simp
  rw [Finset.sum_add_distrib]
  omega

/-- Bound the new steps in a cyclic availability test. There are at
most m² passes, with at most twice as many pieces per round. -/
theorem contraction_step_bound {m : ℕ} (hm : 2 ≤ m) :
    m^2 * 2^(rounds m) ≤ 8*m^5 := by
  have pos : 0 < Nat.clog 2 m := Nat.clog_pos (by decide) hm
  have le : 2^(Nat.clog 2 m) ≤ 2*m := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm
    rw [Nat.pred_eq_sub_one] at h
    rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega,pow_succ]
    omega
  rw [rounds,Nat.mul_comm 3, pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 3)).trans_eq (by ring)

open Lax610153.FiniteBlocks
open scoped Classical

/-- Apply the end choices to the actual surviving fringe, using the
intervals supplied by the *same* finite return cut. A source end is
true and a target end is false. Each restriction joins distinct strips. -/
theorem mate_return_fringe {h : ℝ ≃o ℝ} {Z endpoints : Finset ℝ}
    {I : Set ℝ} {A : Finset ι} {time : ι → ℝ} {b : ℕ}
    {cut : Cut h Z A time b} (data : ReturnFringe cut I endpoints) :
    let U := storedCore h I data.blockAt
    let P := A.filter fun i => ¬cut.drops i ∧ time i ∈ I ∧ time i ∉ U
    ∃ f : ↥data.elementaryFringe → Bool,
      P.card ≤ 4 * (P.filter (fun i =>
        ∃ K J : ↥data.elementaryFringe, (K.val,J.val) ∈ data.restrictions ∧
          time i ∈ K.val ∧ h (time i) ∈ J.val ∧ f K = true ∧ f J = false)).card := by
  intro U P
  let fin := data.finiteFringe.fintype
  have witness (i : ↥P) :
      ∃ p ∈ data.restrictions, time i.val ∈ p.1 ∧ h (time i.val) ∈ p.2 := by
    obtain ⟨a,d,r,t⟩ := Finset.mem_filter.mp i.property
    exact data.coversActual i.val a d r t
  choose p mem src dst using witness
  have shape (i : ↥P) := data.restrictionShape (p i) (mem i)
  let e (i : ↥P) : Pair ↥data.elementaryFringe :=
    ⟨⟨(p i).1,(shape i).1⟩,⟨(p i).2,(shape i).2.1⟩,true,false,
      fun eq => (shape i).2.2.1 (congrArg Subtype.val eq)⟩
  obtain ⟨f,q⟩ := @random_mate _ _ fin Finset.univ e
  rw [Finset.card_univ,Fintype.card_coe] at q
  clear fin
  refine ⟨f,q.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  have used := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr
    ⟨i.property,(e i).left,(e i).right,mem i,src i,dst i,used.1,used.2⟩

end Lax610153Proofs
