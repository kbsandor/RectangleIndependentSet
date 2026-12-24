import Lax610153.ScaleCuts
import Lax610153Proofs.TrailCharge
import Lax610153Proofs.FastHistory
import Lax610153Proofs.SegBitCharges
import Lax610153Proofs.GroupEdgeClose
import Lax610153Proofs.RefinedTableCredit
import Lax610153Proofs.BandRefineStart

/-! The actual scale history carries one version, one evolving
partial tree and the finite family of regions at its current scale.
The extra conclusion removes the initial credit using the first
nonempty spine system. An empty history incurs no loss. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Groups
open Lax610153.Levels Lax610153.Combs Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.GroupSweep Lax610153.SegmentTrees Lax610153.SweepCharges Lax610153.Extensions
open Lax610153.Versions (base)
open Lax610153.ScaleCuts (Quotas weighted)
open scoped Classical

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {ds : List ℕ} {total : ℕ}
variable {m s : ℕ} {g : Rules ι} {policy : Policy S B m s α}
variable {first finish : Level S B m s} {X Z : Sheet m s}
variable {visits : List (Level S B m s × Sheet m s)}
variable {d L K c r a : ℕ} {V : Finset ι} {F : Finset Region}

theorem joining_row_bound (hm : 4 ≤ m) (hs : 4 ≤ s)
    (co : c = (m*s*(base s)^m)^32) (hc : 8 ≤ c)
    (next : followsLevel first finish d X Z) :
    Q finish.book Z ≤ c * (Q first.book X + finish.A.M.ncard) := by
  rcases next with ⟨rfl,_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,bound⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  · rw [co]
    exact bound.trans (Nat.mul_le_mul_right _ (explicit_factor m s hm hs))

/-- The row recurrence holds between each adjacent pair of scales in a
single history. The spine count belongs to the incoming scale. -/
theorem joining_row_history (hm : 4 ≤ m) (hs : 4 ≤ s)
    (co : c = (m*s*(base s)^m)^32) (hc : 8 ≤ c)
    (hist : TrailHistory g policy first X ds finish Z total visits) :
    visits.IsChain (fun p q => Q q.1.book q.2 ≤ c * (Q p.1.book p.2 + q.1.A.M.ncard)) := by
  induction hist with
  | nil => simp
  | @cons k l t X Y Z e total ds tail _ _ next rest ih =>
    obtain ⟨after,rfl⟩ := history_head rest
    exact List.isChain_cons_cons.mpr ⟨joining_row_bound hm hs co hc next,ih⟩

/-- Replacing the actual number of earlier corners by an upper bound
preserves every subsequent prefix quota. -/
theorem quotas_mono {L K a b : ℕ} {q p : List ℕ}
    (le : a ≤ b) (h : Quotas L K a q p) : Quotas L K b q p := by
  induction q generalizing a b p with
  | nil => simp [Quotas] at h
  | cons i tail ih =>
    cases tail with
    | nil =>
      cases p with
      | nil => simp [Quotas] at h
      | cons j rest =>
        cases rest <;> cases j <;> simp [Quotas] at h ⊢
    | cons j rest =>
      cases p with
      | nil => simp [Quotas] at h
      | cons t ts =>
        rw [Quotas] at h ⊢
        exact ⟨h.1.trans (Nat.add_le_add_right le _),ih (Nat.add_le_add_right le _) h.2⟩

noncomputable def rowCounts (visits : List (Level S B m s × Sheet m s)) : List ℕ :=
  visits.map fun p => Q p.1.book p.2

set_option maxHeartbeats 2000000 in
/-- Lemma 4.4. One version and one set of prefix marks per scale for the
whole frame. The exact three charges and the quota recurrence are retained
in the conclusion. The last two inequalities sum these charges by induction. -/
theorem combine_cuts_across_scales (size : proper B) (hm : 4 ≤ m) (hs : 4 ≤ s)
    (co : c = (m*s*(base s)^m)^32) (hc : 8 ≤ c)
    (cap : 48384*(base s)^m ≤ c) (hr : 4096 ≤ r) (group : r = (c^4)^8)
    (unit : K = sweepLimit m s r) (hk : 1 ≤ K) (room : 8*K^2 ≤ L)
    (scale : (c^4)^4*K^2 ≤ L)
    (hist : TrailHistory g policy first X ds finish Z total visits)
    (ratio : (d :: ds).IsChain (fun p q => p = L*q))
    (last : (d :: ds).getLast (by simp) = L) (floor : ∀ e ∈ d :: ds, L ≤ e)
    (v : Fin m) (input : Free S V B)
    (live : ∀ p ∈ visits, ∀ i ∈ V, (∃ j ∈ p.1.q.free, S j = S i) ∨
      ∃ j, protectedAt p.1.book p.2 v j ∧ j.bar = S i)
    (cur : CurrentGroups B S V (L^2) F a) (pack : Packed B S V K d F)
    (count : F.card ≤ 2*Q first.book X) :
    let γ := 16*K^2
    let C := c^4
    ∃ U ⊆ V, isolates S U (boxSet B) (10^100*(L^2)^8) ∧
      ∃ (p : List ℕ) (j : ℕ),
        Quotas L K a (rowCounts visits) p ∧
        C^4*j ≤ c * weighted ds (rowCounts visits).tail ∧
        let cost := Lax610153.ScaleCuts.loss K (rowCounts visits) (d::ds) p j
        V.card - U.card ≤ cost ∧
        C^2*γ*cost ≤ d*(γ*c*Q first.book X+a) + γ*C*historySpineCharge visits (d::ds) ∧
        ((a = 0 ∧ Q first.book X ≤ c ∧
          (∀ p, visits[1]? = some p → 1 ≤ p.1.A.M.ncard)) →
          C^2*γ*cost ≤ γ*C*historySpineCharge visits (d::ds)) := by
  intro γ C
  have ks : 1 ≤ K^2 := pow_pos (by omega : 0 < K) _
  have high : C^4 ≤ L := (Nat.le_mul_of_pos_right _ ks).trans scale
  induction hist generalizing d F a V with
  | nil _ =>
    have eq : d = L := last
    subst d
    refine ⟨V,Finset.Subset.refl _,group_close size hk room input cur pack,[0],0,?_,?_,?_⟩ <;>
      simp [rowCounts,Quotas,weighted,Lax610153.ScaleCuts.loss]
  | @cons f l t X Y Z e n es tail _ adv follow rest ih =>
    obtain ⟨after,rfl⟩ := history_head rest
    have le := floor e (by simp)
    have present := history_present rest (l,Y) List.mem_cons_self
    have price : limits S l.q.free l.A e := advance_contacts adv (by omega)
    obtain ⟨V',smaller,F',bound,sweep,j,localLoss,boundary,price'⟩ := stopped_charge hm hs hr
      (by omega : 4 ≤ c) cap rfl group (high.trans le)
      (k := l) (X := Y) present v price input (live (l,Y) (by simp))
    rw [← unit] at sweep
    have cur0 : CurrentGroups B S V' (L^2) F a := by
      obtain ⟨H,O,M,st⟩ := cur
      exact ⟨H,O,M,st.tree,st.finite,fun i hi => st.located i (smaller hi),
        st.mark,st.small,st.within,st.leaves⟩
    have enough := room.trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
    obtain ⟨u,V'',next,mark,loss,cur'⟩ :=
      advance_groups size hk enough cur0 (restrict_sweeps pack smaller) sweep
    have sub := Finset.Subset.trans next smaller
    rw [List.isChain_cons_cons] at ratio
    obtain ⟨U,inU,iso,ps,bnd,quotas,bd,covered,paid,_⟩ := ih ratio.2 last
      (fun x hx => floor x (List.mem_cons_of_mem _ hx))
      (free_subset input sub) (fun p hp i hi => live p (List.mem_cons_of_mem _ hp) i (sub hi))
      cur' (restrict_sweeps sweep next) bound
    have quota := mark.trans (Nat.add_le_add_left bound a)
    have memory := Nat.add_le_add_left (Nat.mul_le_mul_left (8*K^2)
      (Nat.add_le_add_right count u)) a
    have growth := joining_row_bound hm hs co hc follow
    let restCost := Lax610153.ScaleCuts.loss K (rowCounts ((l,Y) :: after)) (e::es) ps bnd
    have recurrence : Lax610153.ScaleCuts.loss K (rowCounts ((f,X)::(l,Y)::after))
        (d::e::es) (u::ps) (j+bnd) = restCost + (4*Q l.book Y+j) + K*d*u := by
      simp only [restCost,Lax610153.ScaleCuts.loss,rowCounts,List.map_cons,List.tail_cons,
        weighted,List.zipWith_cons_cons,List.sum_cons]
      ring
    refine ⟨U,Finset.Subset.trans inU sub,iso,u::ps,j+bnd,?_,?_,?_⟩
    · change L^2*u ≤ a + 2*Q l.book Y ∧
        Quotas L K (a + 8*K^2*(2*Q f.book X+u)) (rowCounts ((l,Y)::after)) ps
      exact ⟨quota,quotas_mono memory quotas⟩
    · rw [Nat.mul_add]
      refine (Nat.add_le_add boundary bd).trans_eq ?_
      simp only [rowCounts,List.map_cons,List.tail_cons,weighted,List.zipWith_cons_cons,
        List.sum_cons,Nat.mul_add]
    · dsimp only
      rw [recurrence,history_spine_charge_cons]
      refine ⟨?_,?_,?_⟩
      · change V''.card - U.card ≤ restCost at covered
        omega
      · exact fast_credit hc hk scale ratio.1 quota memory growth price' paid
      · rintro ⟨zero,init,nonempty⟩
        have b : 1 ≤ l.A.M.ncard := nonempty (l,Y) rfl
        exact fast_credit_initial hc hk scale ratio.1 quota memory growth b init zero price' paid

end Lax610153Proofs
