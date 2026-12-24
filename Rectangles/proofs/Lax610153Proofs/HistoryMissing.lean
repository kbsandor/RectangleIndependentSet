import Lax610153Proofs.HistoryAbsorb

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Overlay Lax610153.StripSchedule Lax610153.RowAccounting Lax610153.MixedCost
open Lax610153.Versions (Initial)
open scoped BigOperators

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

private theorem missing_history_start {α : Type} [DecidableEq ι] [LinearOrder α]
    {g : Rules ι} {policy : Policy S B m s α}
    {k t : Level S B m s} {X Z : Sheet m s} {ds : List ℕ} {total : ℕ}
    {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy k X ds t Z total visits) :
    ∃ tail, visits = (k,X) :: tail := by
  cases hist
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

variable {α : Type} [DecidableEq ι] [LinearOrder α]
variable {g : Rules ι} {policy : Policy S B m s α}
variable {first last : Level S B m s} {X Y : Sheet m s}
variable {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}

/-- A positive threshold weights the associated spine count by at least one. -/
theorem history_total_le_spine_charge (d : ℕ)
    (hist : TrailHistory g policy first X ds last Y total visits)
    (positive : ∀ e ∈ ds, 0 < e) : total ≤ historySpineCharge visits (d :: ds) := by
  induction hist generalizing d with
  | nil _ => exact Nat.zero_le _
  | @cons k l t X Y Z e total ds tail _ _ _ rest ih =>
    obtain ⟨after, aligned⟩ := missing_history_start rest
    subst tail
    rw [history_spine_charge_cons]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (positive e (List.mem_cons_self ..)))
      (ih e (fun e he => positive e (List.mem_cons_of_mem _ he)))

/-- Choose one version for the entire actual history and bound its set
of ever-missing rods, charging new geometry at the weighted spine budget. -/
theorem history_missing_best (hm : 0 < m) (init : Initial first.A first.book)
    (hist : TrailHistory g policy first X ds last Y total visits)
    (positive : ∀ e ∈ ds, 0 < e) (d : ℕ) :
    (∀ v, (everMissing visits v).Finite) ∧
      ∃ v, (s*m) * (everMissing visits v).ncard ≤
        (4*s) * first.q.free.card + (s*m*64) * historySpineCharge visits (d :: ds) := by
  obtain ⟨finite, cost⟩ := history_missing_cost hist
  have zero (u : Fin m) : missingPairs first.book X.layers u = 0 := by
    simp [missingPairs, init.rods]
  simp only [zero, Finset.sum_const_zero, Nat.mul_zero, Nat.zero_add] at cost
  obtain ⟨v, least⟩ := best_spent hm (fun v => (everMissing visits v).ncard)
  refine ⟨finite, v, ?_⟩
  rw [Nat.mul_assoc s m]
  exact ((Nat.mul_le_mul_left s least).trans cost).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      (Nat.mul_le_mul_left _ (history_total_le_spine_charge d hist positive)))

omit [DecidableEq ι] in
/-- When each recorded strip size dominates its spine count, the same
inequality holds for the weighted sums on the aligned partition list. -/
theorem history_spine_charge_le_potential {F : Finset Segment} {v : Fin m} {L : ℕ}
    {H : Memory} {thresholds : List ℕ} {stages : List (Stage ι s)}
    (parts : Partitions F v (L^2) H visits thresholds stages)
    (spines : ∀ p ∈ visits, p.1.A.M.ncard ≤ Q p.1.book p.2) :
    historySpineCharge visits thresholds ≤ historyPotential L visits thresholds stages := by
  induction parts with
  | last _ => simp [historySpineCharge, historyPotential]
  | @more H k l X Y d ds D tail rest _ later ih =>
    cases ds with
    | nil => cases later
    | cons e es =>
      rw [history_spine_charge_cons, history_potential_cons]
      have here : l.A.M.ncard ≤ Q l.book Y := spines (l,Y) (by simp)
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (here.trans (by omega)))
        (ih (fun p hp => spines p (List.mem_cons_of_mem _ hp)))

end Lax610153Proofs
