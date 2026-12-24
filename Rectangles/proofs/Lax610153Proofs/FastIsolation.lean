import Lax610153Proofs.TrailIsolation
import Lax610153Proofs.FastLift

namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Groups
open Lax610153.Levels Lax610153.Combs Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.GroupSweep Lax610153.SegmentTrees Lax610153.SweepCharges Lax610153.Extensions
open Lax610153.Versions (base)
open Lax610153.FastLift Lax610153.Dissection
open scoped Classical

private theorem initial_prefix_bounds {m s r : ℕ} (hm : 4 ≤ m) (hs : 4 ≤ s)
    (hr : 4096 ≤ r) :
    512*((s+1)*(base s)^m)^2 ≤ sweepLimit m s r ∧
      506*((s+1)*(base s)^m) ≤ sweepLimit m s r := by
  obtain ⟨sq,lin⟩ := sweep_caps hm hs hr
  have le := Nat.mul_le_mul_right ((base s)^m) (show s+1 ≤ r+s+1 by omega)
  exact ⟨(Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)).trans sq,
    (Nat.mul_le_mul_left _ le).trans lin⟩

private theorem first_row_le {m s : ℕ} (hm : 4 ≤ m) (hs : 4 ≤ s) :
    1+m ≤ (m*s*(base s)^m)^32 := by
  have sp : 0 < s := by omega
  have h := Nat.mul_le_mul_left m hs
  have b : 0 < base s := Nat.mul_pos (by decide) (pow_pos sp _)
  exact (by omega : 1+m ≤ m*s).trans ((Nat.le_mul_of_pos_right _ (pow_pos b _)).trans
    (Nat.le_pow (by decide : 0 < 32)))

private theorem retain_budget {k c K M n u z : ℕ} (pos : 1 ≤ k)
    (hc : 256*k ≤ c) (hk : 1 ≤ K) (price : z ≤ 2*M)
    (loss : (c^4)^2*(16*K^2)*(n-u) ≤ 16*K^2*c^4*z)
    (sub : u ≤ n) (first : (1-1/(128*(k:ℚ)))*(M:ℚ) ≤ (n:ℚ)) :
    (1-1/(64*(k:ℚ)))*(M:ℚ) ≤ (u:ℚ) := by
  have pay : (c^4)^2*(n-u) ≤ c^4*(2*M) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*K^2 by positivity)
    rw [← Nat.mul_assoc, Nat.mul_comm (16*K^2), ← Nat.mul_assoc (16*K^2) (c^4)]
    exact loss.trans (Nat.mul_le_mul_left _ price)
  have r := fast_credit_loss pos hc pay
  rw [Nat.cast_sub sub] at r
  have h : (1:ℚ)/(64*k) = 2*(1/(128*k)) := by
    have kp : (0:ℚ) < k := by exact_mod_cast (show 0 < k from pos)
    field_simp
    ring
  rw [h]
  linarith

set_option maxHeartbeats 1400000 in
open Lax610153.StripPolicy Lax610153.WholeStrips in
open Lax610153.Versions (Initial) in
/-- Lemma 4.2 for the full history produced from the segment input. The
initial count is 1+m. All row bounds, transitions and exclusions refer
to the same sequence of sheets, with the same version indices. -/
theorem joining_versions {ι : Type} [DecidableEq ι] (j : ℕ) (pos : 0 < j)
    {B : Cell} (size : proper B) {S : ι → Segment} {V : Finset ι} (input : Free S V B) :
    ∃ (g : Rules ι) (f t : Level S B (m j) (s j)) (X Y : Sheet (m j) (s j))
      (d : ℕ) (ds : List ℕ) (total : ℕ)
      (visits : List (Level S B (m j) (s j) × Sheet (m j) (s j))),
      f.q = ⟨V,∅⟩ ∧ Initial f.A f.book ∧ Q f.book X = 1 + m j ∧
      (∀ v, (X.layers v).rings = ∅ ∧ (Lax610153.Strips.locations (X.paths v)).ncard = 1) ∧
      TrailHistory g MateRound.neutralPolicy
        f X ds t Y total visits ∧
      0 < d ∧ (d :: ds).IsChain (fun p q => p = gap j * q) ∧
      (d :: ds).getLast (by simp) = gap j ∧
      (∀ e ∈ d :: ds, gap j ≤ e) ∧ limits S f.q.free f.A d ∧
      (∀ p, visits[1]? = some p → 1 ≤ p.1.A.M.ncard) ∧
      historySpineCharge visits (d :: ds) ≤ 2 * V.card ∧
      visits.IsChain (fun p q => Q q.1.book q.2 ≤ (m j)^(256*m j) * (Q p.1.book p.2 + q.1.A.M.ncard)) ∧
      (∀ p ∈ visits, ∀ v, ∀ i ∈ members p.2 v, rows i ≤ (m j)^(7*m j)) ∧
      ∃ E : Fin (m j) → Finset ι, (∀ v, E v ⊆ V) ∧ (∑ v, (E v).card) ≤ 8*V.card ∧
        ∀ v, ∀ p ∈ visits, ∀ i ∈ V \ E v,
          (∃ a ∈ p.1.q.free, S a = S i) ∨ ∃ a, protectedAt p.1.book p.2 v a ∧ a.bar = S i := by
  obtain ⟨hm,hs,_,_,_,_,cheap,_⟩ := fast_sizes pos
  let a := Nat.clog 2 ((C j)^4*H j)
  have lower := (fast_gap_lower j pos).2
  have ha : 0 < a := by
    by_contra! bad
    have zero : a = 0 := by omega
    change 300000 ≤ (2:ℕ)^a at lower
    rw [zero,pow_zero] at lower
    omega
  obtain ⟨g,f,t,X,Y,d,ds,n,visits,start,init,rows,single,hist,_,hd,ratio,last,
    floor,price,nonempty,spine⟩ := fast_history (m := m j) (s := s j)
      size input (by omega) (by omega) (by unfold m; omega) rfl ha
  refine ⟨g,f,t,X,Y,d,ds,n,visits,start,init,rows,single,hist,hd,ratio,last,
    floor,price,nonempty,spine,?_,?_⟩
  · have h := joining_row_history (c := c j) hm hs rfl (by omega) hist
    exact h.imp fun _ _ e => e.trans (Nat.mul_le_mul_right _ (joining_parameters pos).2.2)
  obtain ⟨r,rest⟩ := joining_new_links pos input start init hist d
    (fun e he => floor e (List.mem_cons_of_mem _ he)) spine
  refine ⟨fun p hp v i hi => (r p hp v i hi).trans ?_,rest⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (joining_parameters pos).2.1 _

set_option maxHeartbeats 1600000 in
/-- The faster isolation bound for actual disjoint generic segments.
There are no separator, sweep, loss, or update hypotheses. -/
theorem fast_segment_bound (j : ℕ) (pos : 0 < j) (ι : Type) (B : Box ℝ)
    (size : proper B) : SegmentBound ι B (1 / (64*(j:ℚ))) (budget j) := by
  intro S V input
  obtain ⟨hm,hs,hr,hk,room,scale,cheap,cap⟩ := fast_sizes pos
  classical
  obtain ⟨g,f,t,X,Y,d,ds,n,visits,start,init,rows,single,hist,hd,ratio,last,
    floor,price,nonempty,spine,_,_,E,subE,excluded,linked⟩ := joining_versions j pos size input
  obtain ⟨v,T,sub,retain,live⟩ := pairing_selection pos E subE excluded linked
  obtain ⟨p,q⟩ := initial_prefix_bounds hm hs hr
  have present := history_present hist (f,X) (history_endpoints hist).1
  have pack := pack_start (k := f) (X := X) size (by omega) hd present v (single v) price p q
  have sub0 : T ⊆ f.q.free := by rw [start]; exact sub
  have initial := free_subset input sub
  have big : 8 ≤ (gap j)^2 := ((by decide : 8 ≤ 300000).trans (fast_gap_lower j pos).2).trans (Nat.le_pow (by decide))
  have cur := group_start size initial big
  have count : ({boxSet B} : Finset Region).card ≤ 2*Q f.book X := by rw [rows]; simp; omega
  have hc : 8 ≤ c j := by omega
  obtain ⟨U,subU,iso,_,_,_,_,cover,_,paid⟩ := combine_cuts_across_scales size hm hs rfl hc cap hr rfl rfl hk room scale
    hist ratio last floor v initial live cur (restrict_sweeps pack sub0) count
  have initialRows : Q f.book X ≤ c j := by rw [rows]; exact first_row_le hm hs
  refine ⟨U,Finset.Subset.trans subU sub,?_,widen_isolation iso (fast_budget_absorbs_rim j pos)⟩
  exact retain_budget pos cheap hk spine
    ((Nat.mul_le_mul_left _ cover).trans (paid ⟨rfl,initialRows,nonempty⟩))
    (Finset.card_le_card subU) retain

open Lax610153.Shells Lax610153.PreparedShells in
/-- Lemma 3.2. Prepared.loss gives 2/(64r) of the input weight. -/
theorem representative_segments {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F : Region} {Q : Fin n → Box ℝ} (r : ℕ) (hr : 0 < r) (h : ShellFamily R V F Q)
    (w : Fin n → ℚ) (pos : ∀ i ∈ V, 0 < w i) (fr : IsFrame R F) :
    ∃ t k b T E, t ≤ 2048*(Nat.log 2 r + 1) ∧
      Prepared h w (1 / (64*(r:ℚ))) (budget r) t k b T E :=
  representatives_of_segment_bound r hr h w pos fr (fast_segment_bound r hr)

theorem faster_dissection_grid (j : ℕ) (pos : 0 < j) :
    GridDissectionBound (1 / (j:ℚ)) (Lax610153.FastLift.width j) :=
  fast_lift_grid j pos (fast_segment_bound j pos)

theorem faster_dissection (j : ℕ) (pos : 0 < j) :
    DissectionBound (1 / (j:ℚ)) (Lax610153.FastLift.width j) :=
  fast_lift j pos (fast_segment_bound j pos)

end Lax610153Proofs
