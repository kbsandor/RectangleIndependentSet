import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.WholeRows
import Lax610153Proofs.FastLiftParameters
import Lax610153Proofs.HistoryMissing
import Lax610153Proofs.OverlaySurvivors

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Levels Lax610153.StripSchedule Lax610153.SweepCharges
open Lax610153.MixedCost Lax610153.Extensions
open Lax610153.Versions (Initial base)
open scoped BigOperators

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {ds : List ℕ} {total : ℕ}

section Generic

variable {m s : ℕ}
variable {g : Rules ι} {policy : Policy S B m s α}
variable {first finish : Level S B m s} {X Z : Sheet m s}
variable {visits : List (Level S B m s × Sheet m s)}

private theorem history_weighted_total {L : ℕ} (d : ℕ)
    (hist : TrailHistory g policy first X ds finish Z total visits)
    (large : ∀ e ∈ ds, L ≤ e) : L * total ≤ historySpineCharge visits (d :: ds) := by
  induction hist generalizing d with
  | nil _ => simp [historySpineCharge]
  | @cons k l t X Y Z e total ds tail _ _ _ rest ih =>
    obtain ⟨after, rfl⟩ := history_head rest
    rw [history_spine_charge_cons, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (large e List.mem_cons_self))
      (ih e (fun e he => large e (List.mem_cons_of_mem _ he)))

end Generic

private theorem pairing_gap {k : ℕ} (hk : 1 ≤ k) :
    32768 * k ≤ Lax610153.FastLift.gap k := by
  open Lax610153.FastLift in
  have hs : 32 ≤ s k := (show 32 ≤ m k by unfold m; omega).trans (fast_m_le_s k)
  have hbase : 0 < base (Lax610153.FastLift.s k) := by unfold base; positivity
  have le : Lax610153.FastLift.m k * 32 ≤ Lax610153.FastLift.Z k := by
    unfold Lax610153.FastLift.Z
    exact (Nat.mul_le_mul_left _ hs).trans (Nat.le_mul_of_pos_right _ (pow_pos hbase _))
  have eq : Lax610153.FastLift.m k * 32 = 32768*k := by
    unfold Lax610153.FastLift.m
    omega
  exact eq ▸ le.trans (fast_gap_ge_Z k)

open Lax610153.FastLift

open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.WholeStrips

/-- A level is a panel and a real coordinate. The Boolean on a tick
selects the outgoing copy. The walk can revisit a level and use a link
more than once. Matching makes the actual edges common to all versions. -/
theorem common_walk {A : Lax610153.Predecessor.Source B} {m s : ℕ}
    (r : Lax610153.Versions.Record A m s) (x : Tick) (n : ℕ) (J : Finset (Fin m))
    (nonempty : J.Nonempty) (available : ∀ v ∈ J, r.X v x n) :
    ∃ W : ℕ → Tick, W 0 = x ∧ follows r.P n W ∧ (∀ v ∈ J, follows (r.U v) n W) ∧
      n + 1 ≤ (base s) ^ (m - J.card) := by
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨_,run⟩ := r.real u x n (available u hu)
  obtain ⟨W,path,start,_⟩ := journey_run run
  have all : follows r.P n W := fun i hi => r.sub u _ _ (path i hi)
  refine ⟨W,start,all,?_,r.bound x n J ⟨u,hu⟩ available⟩
  intro v hv
  obtain ⟨_,go⟩ := r.real v x n (available v hv)
  obtain ⟨Y,otherPath,beginAt,_⟩ := journey_run go
  have same := actual_trace r.pairs.matching all
    (show follows r.P n Y from fun i hi => r.sub v _ _ (otherPath i hi)) (start.trans beginAt.symm)
  intro i hi
  rw [same i hi.le,same (i+1) hi]
  exact otherPath i hi

/-- The parameters used in the proof of Lemma 4.2. The block size is
m². The length factor is at most m⁷ and the factor in the row
recurrence is at most m^(256m). -/
theorem joining_parameters {k : ℕ} (hk : 0 < k) :
    s k ≤ (m k)^2 ∧ base (s k) ≤ (m k)^7 ∧ c k ≤ (m k)^(256*m k) := by
  have big : 20 ≤ m k := by unfold m; omega
  have short : s k ≤ (m k)^2 := le_rfl
  have b : base (s k) ≤ (m k)^7 := calc
    _ = 20*((m k)^2)^3 := rfl
    _ ≤ m k*((m k)^2)^3 := Nat.mul_le_mul_right _ big
    _ = _ := by ring
  have z : Z k ≤ (m k)^(8*m k) := calc
    _ ≤ m k*(m k)^2*((m k)^7)^(m k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ short) (Nat.pow_le_pow_left b _)
    _ = (m k)^((1+2)+7*m k) := by rw [← pow_mul,pow_add,pow_add,pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨short,b,(Nat.pow_le_pow_left z 32).trans_eq ?_⟩
  rw [← pow_mul,show 8*m k*32 = 256*m k by ring]

/-- The walk invariant of Section 4.2 with c = 7. Every version in
the given set uses the very same sequence of links. -/
theorem version_walk {k : ℕ} (hk : 0 < k) {A : Lax610153.Predecessor.Source B}
    (r : Lax610153.Versions.Record A (m k) (s k)) (x : Tick) (n : ℕ)
    (J : Finset (Fin (m k))) (nonempty : J.Nonempty) (available : ∀ v ∈ J, r.X v x n) :
    ∃ W : ℕ → Tick, W 0 = x ∧ follows r.P n W ∧ (∀ v ∈ J, follows (r.U v) n W) ∧
      n + 1 ≤ (m k) ^ (7 * (m k - J.card)) := by
  obtain ⟨W,first,all,each,bound⟩ := common_walk r x n J nonempty available
  rw [pow_mul]
  exact ⟨W,first,all,each,bound.trans (Nat.pow_le_pow_left (joining_parameters hk).2.1 _)⟩

/-- Lemma 4.2 at the parameters used for the rectangle lift. A version
is fixed for the whole history. Its exclusions include even a temporary
loss of support. Thus each remaining assigned segment is represented
at every subsequent scale. The total loss is at most 8n across m versions. -/
theorem joining_new_links {k : ℕ} (hk : 1 ≤ k)
    {V : Finset ι} {g : Rules ι} {policy : Policy S B (m k) (s k) α}
    {first finish : Level S B (m k) (s k)} {X Z : Sheet (m k) (s k)}
    {visits : List (Level S B (m k) (s k) × Sheet (m k) (s k))}
    (input : Free S V B) (start : first.q = ⟨V,∅⟩) (init : Initial first.A first.book)
    (hist : TrailHistory g policy first X ds finish Z total visits)
    (d : ℕ) (large : ∀ e ∈ ds, gap k ≤ e)
    (bound : historySpineCharge visits (d::ds) ≤ 2*V.card) :
    (∀ p ∈ visits, ∀ v, ∀ i ∈ members p.2 v, rows i ≤ (base (s k))^(m k)) ∧
    ∃ E : Fin (m k) → Finset ι, (∀ v, E v ⊆ V) ∧ (∑ v, (E v).card) ≤ 8*V.card ∧
      ∀ v, ∀ p ∈ visits, ∀ i ∈ V \ E v,
        (∃ j ∈ p.1.q.free, S j = S i) ∨ ∃ j, protectedAt p.1.book p.2 v j ∧ j.bar = S i := by
  classical
  have hs : 0 < s k := (show 0 < m k by unfold m; omega).trans_le (fast_m_le_s k)
  obtain ⟨finite,cost⟩ := history_missing_cost hist
  have zero (u : Fin (m k)) : missingPairs first.book X.layers u = 0 := by
    simp [missingPairs, init.rods]
  simp only [zero,Finset.sum_const_zero,Nat.mul_zero,Nat.zero_add,start] at cost
  let J := fun v => (finite v).toFinset.image Rod.bar
  let E := fun v => V.filter (fun i => S i ∈ J v)
  have count (v : Fin (m k)) : (E v).card ≤ (everMissing visits v).ncard := by
    refine (original_charges input (J v)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ (finite v)]
    exact Finset.card_image_le
  refine ⟨fun p hp v i hi => (strip_intervals hs (history_present hist p hp) hi).1,
    E,fun v => Finset.filter_subset _ _,?_,?_⟩
  · have weighted := (history_weighted_total d hist large).trans bound
    have decay := (Nat.mul_le_mul_right total (pairing_gap hk)).trans weighted
    have sizes : m k*64*total ≤ 4*V.card := by
      calc
        _ = 2*(32768*k*total) := by unfold m; ring
        _ ≤ 2*(2*V.card) := Nat.mul_le_mul_left 2 decay
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ hs
    refine ((Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun v _ => count v))).trans cost).trans ?_
    calc
      _ ≤ 4*s k*V.card + s k*(4*V.card) := by
        rw [Nat.mul_assoc (s k) (m k) 64, Nat.mul_assoc (s k)]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ sizes)
      _ = _ := by ring
  · intro v p hp i hi
    obtain ⟨hi,notExcluded⟩ := Finset.mem_sdiff.mp hi
    have firstFree : i ∈ first.q.free := by rwa [start]
    rcases history_segment hist firstFree p hp with free | ⟨j,assigned,eq⟩
    · exact Or.inl free
    · have clean : j ∉ everMissing visits v := fun mem =>
        notExcluded (Finset.mem_filter.mpr ⟨hi,Finset.mem_image.mpr ⟨j,(finite v).mem_toFinset.mpr mem,eq⟩⟩)
      exact Or.inr ⟨j,represented_at_clean_visit hp assigned clean,eq⟩

/-- One version represents all selected segments whenever they have been
assigned at a visit. The loss charges each ever-missing rod only once. -/
theorem pairing_selection {k : ℕ} (hk : 1 ≤ k)
    {V : Finset ι}
    {visits : List (Level S B (m k) (s k) × Sheet (m k) (s k))}
    (E : Fin (m k) → Finset ι) (sub : ∀ v, E v ⊆ V) (cost : (∑ v, (E v).card) ≤ 8*V.card)
    (linked : ∀ v, ∀ p ∈ visits, ∀ i ∈ V \ E v,
      (∃ j ∈ p.1.q.free, S j = S i) ∨ ∃ j, protectedAt p.1.book p.2 v j ∧ j.bar = S i) :
    ∃ v : Fin (m k), ∃ T ⊆ V,
      (1-1/(128*(k:ℚ))) * (V.card:ℚ) ≤ (T.card:ℚ) ∧
      ∀ p ∈ visits, ∀ i ∈ T, (∃ j ∈ p.1.q.free, S j = S i) ∨
        (∃ j, protectedAt p.1.book p.2 v j ∧ j.bar = S i) := by
  classical
  obtain ⟨v,least⟩ := best_spent (show 0 < m k by unfold m; positivity) (fun v => (E v).card)
  have price : 128*k*(E v).card ≤ V.card := by
    have raw := least.trans cost
    rw [show m k = 8*(128*k) by unfold m; ring, Nat.mul_assoc] at raw
    exact Nat.le_of_mul_le_mul_left raw (by decide)
  refine ⟨v,V \ E v,Finset.sdiff_subset,?_,linked v⟩
  have pos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k from hk)
  have paid : (128:ℚ)*k*(E v).card ≤ V.card := by exact_mod_cast price
  rw [Finset.card_sdiff_of_subset (sub v),Nat.cast_sub (Finset.card_le_card (sub v)),
    sub_mul, one_mul, one_div, inv_mul_eq_div]
  exact sub_le_sub_left ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact paid)) _

end Lax610153Proofs
