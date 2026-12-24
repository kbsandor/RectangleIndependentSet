import Lax610153Proofs.StagePotential
import Lax610153Proofs.TrailRods
import Mathlib.Data.List.Chain

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Levels
open Lax610153.Versions (base)
open Lax610153.Overlay Lax610153.StripSchedule Lax610153.RowAccounting

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

private noncomputable def stageValue (L : ℕ)
    (l : Level S B m s) (Y : Sheet m s) (D : Stage ι s) : ℕ :=
  Q l.book Y + (interiorCorners B D.next.earlier).ncard + L * selected D

/-- Each stage is charged at the next visit's threshold. The terminal
visit has no stage and contributes zero to this sum. -/
noncomputable def historyPotential (L : ℕ) :
    List (Level S B m s × Sheet m s) → List ℕ → List (Stage ι s) → ℕ
  | _ :: (l,Y) :: visits, _ :: d' :: ds, D :: stages =>
    d' * stageValue L l Y D + historyPotential L ((l,Y) :: visits) (d' :: ds) stages
  | _, _, _ => 0

/-- The dyadic spine charge pairs the actual thresholds with actual visits
and omits the first, empty system. -/
noncomputable def historySpineCharge (visits : List (Level S B m s × Sheet m s))
    (thresholds : List ℕ) : ℕ :=
  (List.zipWith (fun d p => d * p.1.A.M.ncard) thresholds.tail visits.tail).sum

theorem history_potential_cons (L d e : ℕ) (k l : Level S B m s) (X Y : Sheet m s)
    (visits : List (Level S B m s × Sheet m s)) (ds : List ℕ)
    (D : Stage ι s) (stages : List (Stage ι s)) :
    historyPotential L ((k,X) :: (l,Y) :: visits) (d :: e :: ds) (D :: stages) =
      e * (Q l.book Y + (interiorCorners B D.next.earlier).ncard + L * selected D) +
        historyPotential L ((l,Y) :: visits) (e :: ds) stages := rfl

theorem history_spine_charge_cons (d e : ℕ) (k l : Level S B m s) (X Y : Sheet m s)
    (visits : List (Level S B m s × Sheet m s)) (ds : List ℕ) :
    historySpineCharge ((k,X) :: (l,Y) :: visits) (d :: e :: ds) =
      e * l.A.M.ncard + historySpineCharge ((l,Y) :: visits) (e :: ds) := rfl

private theorem history_start {α : Type} [DecidableEq ι] [LinearOrder α]
    {g : Rules ι} {policy : Policy S B m s α}
    {k t : Level S B m s} {X Z : Sheet m s} {ds : List ℕ} {total : ℕ}
    {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy k X ds t Z total visits) :
    ∃ tail, visits = (k,X) :: tail := by
  cases hist
  · exact ⟨[], rfl⟩
  · exact ⟨_, rfl⟩

private theorem combine_potential {C e p q q' T b charge : ℕ}
    (head : p ≤ C * (q + b)) (next : q' ≤ p)
    (tail : T ≤ 2 * C * charge + e * q') :
    e * p + T ≤ 2 * C * (e * b + charge) + 2 * C * (e * q) := by
  calc
    _ ≤ e * p + (2 * C * charge + e * p) :=
      Nat.add_le_add_left (tail.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ next) _)) _
    _ = (2 * e) * p + 2 * C * charge := by ring
    _ ≤ (2 * e) * (C * (q + b)) + 2 * C * charge :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ head) _
    _ = _ := by ring

variable {α : Type} [DecidableEq ι] [LinearOrder α]
variable {g : Rules ι} {policy : Policy S B m s α}
variable {F : Finset Segment} {v : Fin m} {L d total : ℕ}
variable {k t : Level S B m s} {X Z : Sheet m s}
variable {ds : List ℕ} {visits : List (Level S B m s × Sheet m s)}
variable {stages : List (Stage ι s)}

private theorem history_potential_credit (hm : 4 ≤ m) (hs : 4 ≤ s)
    (hL : 2 * ((m * s * (base s)^m)^32)^4 ≤ L) {H : Memory}
    (parts : Partitions F v (L^2) H visits (d :: ds) stages)
    (hist : TrailHistory g policy k X ds t Z total visits)
    (ratios : (d :: ds).IsChain (fun d e => d = L * e)) :
    historyPotential L visits (d :: ds) stages ≤
      2 * ((m * s * (base s)^m)^32)^4 * historySpineCharge visits (d :: ds) +
        d * (Q k.book X + (interiorCorners B H.earlier).ncard) := by
  let C := ((m * s * (base s)^m)^32)^4
  have cPos : 0 < C := by
    have mp : 0 < m := by omega
    have sp : 0 < s := by omega
    dsimp [C, base]
    positivity
  have hLC : 2 * C ≤ L := hL
  have lPos : 1 ≤ L := by omega
  induction hist generalizing H d stages with
  | nil present =>
    simp [historyPotential, historySpineCharge]
  | @cons k l t X Y Z e total ds tail _ _ follow rest ih =>
    obtain ⟨after, aligned⟩ := history_start rest
    subst tail
    cases parts with
    | more here later =>
      rename_i D remaining
      have split := List.isChain_cons_cons.mp ratios
      have stage : stageValue L l Y D ≤ C *
          (Q k.book X + (interiorCorners B H.earlier).ncard + l.A.M.ncard) :=
        stage_potential_step hm hs lPos here follow
      have smaller : Q l.book Y + (interiorCorners B D.next.earlier).ncard ≤ stageValue L l Y D :=
        Nat.le_add_right _ _
      have tailBound := ih later split.2
      have calcBound := combine_potential stage smaller tailBound
      change e * stageValue L l Y D + historyPotential L ((l,Y) :: after) (e :: ds) remaining ≤
        2 * C * (e * l.A.M.ncard + historySpineCharge ((l,Y) :: after) (e :: ds)) +
          d * (Q k.book X + (interiorCorners B H.earlier).ncard)
      refine calcBound.trans (Nat.add_le_add_left ?_ _)
      simpa only [split.1, Nat.mul_assoc] using
        Nat.mul_le_mul_right (e * (Q k.book X + (interiorCorners B H.earlier).ncard)) hLC

/-- The indexed partition and trail align every stage with its actual next
visit and threshold. The initial stage consumes no incoming credit. -/
theorem history_potential_absorb (hm : 4 ≤ m) (hs : 4 ≤ s)
    (hL : 2 * ((m * s * (base s)^m)^32)^4 ≤ L)
    (parts : Partitions F v (L^2) emptyMemory visits (d :: ds) stages)
    (hist : TrailHistory g policy k X ds t Z total visits)
    (ratios : (d :: ds).IsChain (fun d e => d = L * e))
    (init : Q k.book X = 1 + m)
    (spine : ∀ p, visits[1]? = some p → 1 ≤ p.1.A.M.ncard) :
    historyPotential L visits (d :: ds) stages ≤
      2 * ((m * s * (base s)^m)^32)^4 * historySpineCharge visits (d :: ds) := by
  let C := ((m * s * (base s)^m)^32)^4
  have cPos : 0 < C := by
    have mp : 0 < m := by omega
    have sp : 0 < s := by omega
    dsimp [C, base]
    positivity
  have lTwo : 2 ≤ L := by omega
  cases hist with
  | nil present =>
    simp [historyPotential, historySpineCharge]
  | @cons k l t X Y Z e total ds tail _ _ follow rest =>
    obtain ⟨after, aligned⟩ := history_start rest
    subst tail
    cases parts with
    | more here later =>
      rename_i D remaining
      have hit : 1 ≤ l.A.M.ncard := spine (l,Y) rfl
      have stage : stageValue L l Y D ≤ C * (0 + l.A.M.ncard) := by
        rw [Nat.zero_add]
        exact stage_potential_initial hm hs lTwo here follow rfl init hit
      have smaller : Q l.book Y + (interiorCorners B D.next.earlier).ncard ≤ stageValue L l Y D :=
        Nat.le_add_right _ _
      have tailBound := history_potential_credit hm hs hL later rest (List.isChain_cons_cons.mp ratios).2
      have calcBound := combine_potential stage smaller tailBound
      change e * stageValue L l Y D + historyPotential L ((l,Y) :: after) (e :: ds) remaining ≤
        2 * C * (e * l.A.M.ncard + historySpineCharge ((l,Y) :: after) (e :: ds))
      simpa only [Nat.mul_zero, Nat.add_zero] using calcBound

end Lax610153Proofs
