import Lax610153Proofs.TrimHistory
import Lax610153Proofs.HistoryAbsorb
import Lax610153Proofs.OverlaySchedule
import Mathlib.Data.Nat.Size

/-!
# Fixed powers for the faster scale history

Revised manuscript lines 1424–1433.
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Predecessor Lax610153.Versions Lax610153.Levels
open Lax610153.StripSchedule Lax610153.StripPolicy Lax610153.StripFamily Lax610153.Strips
open Lax610153.SweepCharges
open scoped Classical

private def powerThresholds (L : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => L^(n+1) :: powerThresholds L n

private theorem power_thresholds_chain (L n : ℕ) :
    (L^(n+1) :: powerThresholds L n).IsChain (fun p q => p = L * q) := by
  induction n with
  | zero => simp [powerThresholds]
  | succ n ih =>
    rw [powerThresholds, List.isChain_cons_cons]
    exact ⟨by rw [pow_succ'], ih⟩

private theorem power_thresholds_last (L n : ℕ) :
    (L^(n+1) :: powerThresholds L n).getLast (by simp) = L := by
  induction n with
  | zero => simp [powerThresholds]
  | succ n ih => simpa only [powerThresholds, List.getLast_cons_cons] using ih

private theorem power_thresholds_positive {L : ℕ} (pos : 0 < L) (n : ℕ) :
    ∀ d ∈ powerThresholds L n, 0 < d := by
  induction n with
  | zero => simp [powerThresholds]
  | succ n ih => simpa [powerThresholds, List.forall_mem_cons, pow_pos pos] using ih

private theorem threshold_floor {L d : ℕ} {ds : List ℕ} (one : 1 ≤ L)
    (ratio : (d :: ds).IsChain (fun p q => p = L * q))
    (terminal : (d :: ds).getLast (by simp) = L) :
    ∀ e ∈ d :: ds, L ≤ e := by
  induction ds generalizing d with
  | nil =>
    simpa using terminal.ge
  | cons e ds ih =>
    obtain ⟨r, tail⟩ := List.isChain_cons_cons.mp ratio
    have lower := ih tail (by simpa only [List.getLast_cons_cons] using terminal)
    intro t ht
    rcases List.mem_cons.mp ht with rfl | h
    · rw [r]
      exact (lower e List.mem_cons_self).trans (Nat.le_mul_of_pos_left _ one)
    · exact lower t h

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {g : Rules ι} {m s : ℕ}
variable {policy : Policy S B m s α}

private theorem fixed_power_schedule
    {first finish : Level S B m s} {ds : List ℕ} {total : ℕ}
    (hist : Run g policy first ds finish total)
    (positive : ∀ e ∈ ds, 0 < e) :
    ∃ stops : List (ℕ × FixedGeometry S B), FixedSchedule g (fixedGeometry first) stops ∧
      stops.map Prod.fst = ds := by
  induction hist with
  | nil _ => exact ⟨[], .nil, rfl⟩
  | @cons first next finish e ds total move rest ih =>
    obtain ⟨stops, schedule, eq⟩ := ih (fun e he => positive e (List.mem_cons_of_mem _ he))
    exact ⟨(e, fixedGeometry next) :: stops,
      .cons (positive e List.mem_cons_self) (fixed_advance move) schedule, by simp [eq]⟩

private theorem trim_power_schedule {L : ℕ} {first : FixedGeometry S B}
    {stops : List (ℕ × FixedGeometry S B)} (schedule : FixedSchedule g first stops) :
    ∀ d : ℕ, Stopped S B g d first.q →
      (d :: stops.map Prod.fst).IsChain (fun p q => p = L * q) →
      (d :: stops.map Prod.fst).getLast (by simp) = L →
      ∃ e : ℕ, FixedSchedule g first (trimStops stops) ∧ Stopped S B g e first.q ∧
        (e :: (trimStops stops).map Prod.fst).IsChain (fun p q => p = L * q) ∧
        (e :: (trimStops stops).map Prod.fst).getLast (by simp) = L := by
  induction schedule with
  | nil =>
    intro d stopped ratios terminal
    exact ⟨d, .nil, stopped, ratios, terminal⟩
  | @cons first next e rest positive move tail ih =>
    intro d stopped ratios terminal
    by_cases empty : next.marks.ncard = 0
    · have unchanged := fixed_advance_empty move empty
      have ratios' := (List.isChain_cons_cons.mp ratios).2
      have terminal' : (e :: rest.map Prod.fst).getLast (by simp) = L := by
        simpa only [List.map_cons, List.getLast_cons_cons] using terminal
      obtain ⟨b, built, stop, chain, last⟩ := ih e move.stop ratios' terminal'
      have trimEq : trimStops ((e, next) :: rest) = trimStops rest := by
        simp [trimStops, zeroSpineStop, empty]
      rw [trimEq]
      exact ⟨b, unchanged ▸ built, unchanged ▸ stop, chain, last⟩
    · have trimEq : trimStops ((e, next) :: rest) = (e, next) :: rest := by
        simp [trimStops, zeroSpineStop, empty]
      rw [trimEq]
      exact ⟨d, .cons positive move tail, stopped, ratios, terminal⟩

/-- For consecutive thresholds differing by a factor of at least two,
already inserted spines have enough credit to pay for their appearances
at every remaining scale. Each new spine is paid for by its insertion. -/
theorem fast_history_charge {L d total : ℕ} (two : 2 ≤ L)
    {first finish : Level S B m s} {X Z : Sheet m s} {ds : List ℕ}
    {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds finish Z total visits)
    (ratio : (d :: ds).IsChain (fun p q => p = L * q)) :
    historySpineCharge visits (d :: ds) ≤ 2 * first.q.free.card + d * first.A.M.ncard := by
  induction hist generalizing d with
  | nil _ => simp [historySpineCharge]
  | @cons first next finish X Y Z e total ds visits _ move _ rest ih =>
    have tail := (List.isChain_cons_cons.mp ratio).2
    have incoming := (List.isChain_cons_cons.mp ratio).1
    obtain ⟨after, rfl⟩ := history_head rest
    rw [history_spine_charge_cons]
    have increment := advance_spine_charge move
    have count : first.A.M.ncard ≤ next.A.M.ncard :=
      Set.ncard_le_ncard move.marks (next.A.plan.diagram.finite.subset next.A.plan.spines.sub)
    have enlarged :
        e * next.A.M.ncard + next.q.free.card ≤ first.q.free.card + e * first.A.M.ncard := by
      have eq := Nat.sub_add_cancel count
      have scale := congrArg (fun t : ℕ => e * t) eq
      rw [Nat.mul_add] at scale
      omega
    have carry : (2 * e) * first.A.M.ncard ≤ d * first.A.M.ncard := by
      rw [incoming]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ two)
    calc
      _ ≤ e * next.A.M.ncard + (2 * next.q.free.card + e * next.A.M.ncard) :=
        Nat.add_le_add_left (ih tail) _
      _ = 2 * (e * next.A.M.ncard + next.q.free.card) := by ring
      _ ≤ 2 * (first.q.free.card + e * first.A.M.ncard) := Nat.mul_le_mul_left _ enlarged
      _ = 2 * first.q.free.card + (2 * e) * first.A.M.ncard := by ring
      _ ≤ _ := Nat.add_le_add_left carry _

/-- Run the actual update at descending powers of the fixed ratio, keeping
one initial empty system and ending at the ratio itself. -/
theorem fast_history {ι : Type} [DecidableEq ι] {S : ι → Segment} {B : Cell}
    {V : Finset ι} {m s a : ℕ} (size : proper B) (input : Free S V B)
    (hm : 0 < m) (hs : 2 ≤ s)
    (large : 1024 ≤ m) (square : s = m^2) (ha : 0 < a) :
    ∃ (g : Rules ι) (first finish : Level S B m s) (X Z : Sheet m s)
      (d : ℕ) (ds : List ℕ) (total : ℕ) (visits : List (Level S B m s × Sheet m s)),
      first.q = ⟨V, ∅⟩ ∧ Initial first.A first.book ∧ Q first.book X = 1 + m ∧
      (∀ u, (X.layers u).rings = ∅ ∧ (locations (X.paths u)).ncard = 1) ∧
      TrailHistory g MateRound.neutralPolicy
        first X ds finish Z total visits ∧
      Stopped S B g d first.q ∧ 0 < d ∧ (d :: ds).IsChain (fun p q => p = 2^a * q) ∧
      (d :: ds).getLast (by simp) = 2^a ∧
      (∀ e ∈ d :: ds, 2^a ≤ e) ∧ limits S first.q.free first.A d ∧
      (∀ p, visits[1]? = some p → 1 ≤ p.1.A.M.ncard) ∧
      historySpineCharge visits (d :: ds) ≤ 2 * V.card := by
  let g : Rules ι := fun _ _ => ⟨∅, ∅, 1, zero_lt_one⟩
  let n := Nat.size V.card
  let L := (2 : ℕ)^a
  have two : 2 ≤ L := by
    simpa [L] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ a by omega)
  have lPos : 0 < L := by omega
  let fullThresholds := powerThresholds L n
  have positive : ∀ d ∈ fullThresholds, 0 < d := power_thresholds_positive lPos n
  obtain ⟨first, start, init⟩ := MateRound.initial_neutral_level size input m (by omega : 0 < s)
  obtain ⟨X, firstSheet, sizeX, rows⟩ := first_sheet init (by omega : 0 < s)
  obtain ⟨last, fullTotal, run⟩ :=
    MateRound.all_neutral_levels hm (by omega : 0 < s) g first fullThresholds positive
  obtain ⟨stops, schedule, thresholds⟩ := fixed_power_schedule run positive
  let d0 := L^(n+1)
  have stopped : Stopped S B g d0 first.q := by
    apply stopped_above_free_count
    rw [start]
    refine (Nat.lt_size_self V.card).trans_le ?_
    exact (Nat.pow_le_pow_left two n).trans (Nat.pow_le_pow_right lPos (by omega))
  have chain : (d0 :: stops.map Prod.fst).IsChain (fun p q => p = L * q) := by
    rw [thresholds]
    exact power_thresholds_chain L n
  have lastThreshold : (d0 :: stops.map Prod.fst).getLast (by simp) = L := by
    simpa only [thresholds] using power_thresholds_last L n
  obtain ⟨d, retained, stop, ratios, terminal⟩ :=
    trim_power_schedule schedule d0 stopped chain lastThreshold
  let ds := (trimStops stops).map Prod.fst
  have floor : ∀ e ∈ d :: ds, L ≤ e := threshold_floor (by omega) ratios terminal
  have dPos : 0 < d := lPos.trans_le (floor d List.mem_cons_self)
  obtain ⟨finish, Z, total, visits, history, actual⟩ :=
    rebuild_fixed_history hm hs large square retained first X rfl firstSheet
  have firstSpine (p : Level S B m s × Sheet m s) (here : visits[1]? = some p) :
      1 ≤ p.1.A.M.ncard := by
    have same := congrArg (fun l : List (FixedGeometry S B) => l[1]?) actual
    simp only [List.getElem?_map, here, Option.map_some] at same
    have atHead : (trimStops stops).head?.map Prod.snd = some (fixedGeometry p.1) := by
      simpa only [List.getElem?_cons_succ, ← List.head?_eq_getElem?, List.head?_map] using same.symm
    obtain ⟨q, hq, eq⟩ := Option.map_eq_some_iff.mp atHead
    have count := trim_stops_head_positive hq
    rw [eq] at count
    exact count
  have charge := fast_history_charge two history ratios
  rw [init.marks, Set.ncard_empty, Nat.mul_zero, Nat.add_zero, start] at charge
  exact ⟨g, first, finish, X, Z, d, ds, total, visits, start, init, sizeX, rows, history,
    stop, dPos, ratios, terminal, floor, initial_contacts init first.recorded dPos stop,
    firstSpine, charge⟩

end Lax610153Proofs
