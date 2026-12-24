import Lax610153Proofs.MateStage
namespace Lax610153Proofs.MateRound
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions (Record)
open Lax610153.Strips Lax610153.BandMaps Lax610153.Paths
open Lax610153.ItineraryWindows Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Returns Lax610153.ReturnBands
open scoped Classical
variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
variable {P Q : Lax610153.Walks.System} {W : Set Strip} {D : Set Tick} {S : Strip}

open MateWalk MateTiling MateRestrict
open Lax610153.Extensions Lax610153.RandomMate Lax610153.MixedCost
open Lax610153.Versions (base)
variable {P₀ Q₀ E : Lax610153.Walks.System} {k d t b : ℕ}
variable {V : Finset Rod} {a b' : Rod → Tick}

theorem iterate_stages (hs : 0 < s) (old : ∀ x y, P₀ x y → r.P x y)
    (fresh : ∀ x y, Q₀ x y → r.P x y)
    (initial : Stage r P₀ Q₀ E k V a b' 0) :
    ∃ H : Stage r P₀ Q₀ E k V a b' (rounds m),
      mass H ≤ growth s ^ rounds m * mass initial ∧ m * H.pending.card ≤ V.card := by
  let next := fun (i : ℕ) (X : Stage r P₀ Q₀ E k V a b' i) =>
    (next_stage hs old fresh X).choose
  let run : ∀ i : ℕ, Stage r P₀ Q₀ E k V a b' i :=
    Nat.rec (motive := fun i => Stage r P₀ Q₀ E k V a b' i) initial next
  have step (i : ℕ) : mass (run (i+1)) ≤ growth s * mass (run i) ∧
      4*(run (i+1)).pending.card ≤ 3*(run i).pending.card :=
    (next_stage hs old fresh (run i)).choose_spec
  have size (i : ℕ) : mass (run i) ≤ growth s ^ i * mass initial := by
    induction i with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ i ih =>
      rw [pow_succ',Nat.mul_assoc]
      exact (step i).1.trans (Nat.mul_le_mul_left _ ih)
  have contracts : Contracts (fun i => (run i).pending.card) := fun i => (step i).2
  exact ⟨run _,size _,(mate_rounds contracts m).trans (Finset.card_le_card initial.pend)⟩

theorem stage_loss (hm : 0 < m) (hs : s = m^2)
    (H : Stage r P₀ Q₀ E k V a b' d) (cap : d ≤ m) (few : m * H.pending.card ≤ V.card) :
    m * (H.dropped ∪ H.pending).card ≤ 2*V.card := by
  have lost : m*H.dropped.card ≤ V.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [← Nat.mul_assoc,← pow_two,← hs]
    exact H.count.trans (Nat.mul_le_mul_right _ cap)
  refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
  rw [Nat.mul_add,two_mul]
  exact Nat.add_le_add lost few

theorem stage_result (H : Stage r P₀ Q₀ E k V a b' d)
    (old : ∀ x y, P₀ x y → r.P x y) (fresh : ∀ x y, Q₀ x y → r.P x y)
    (hs : 0 < s) (cap : s*(2*2^d+1) < base s)
    (price : 2*((k+1)*2^d)*mass H ≤ repack r t b) :
    Contracted r P₀ Q₀ E t b ⟨H.P,H.Z⟩ := by
  have positive : 0 < (k+1)*2^d := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have cost : domainCost H.P (repack r t b) := by
    have lengths (u : Strip) (hu : u ∈ H.W) : u.len ≤ (k+1)*2^d-1 := by
      have path := H.til.valid u hu
      obtain ⟨x,hx⟩ := (start_band path).nonempty
      exact H.shortP _ _ (path.trace x hx).1
    have rows := (strip_count H.til.finite lengths).2
    rw [Nat.sub_add_cancel positive] at rows
    apply domain_raise (strip_domain H.pair H.til H.dom H.flip)
    apply le_trans _ price
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (rows.trans (Nat.mul_le_mul_left _ (by unfold mass; omega)))
  have count : H.Z.ncard ≤ repack r t b := by
    apply le_trans _ price
    exact (show H.Z.ncard ≤ mass H by unfold mass; omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨⟨H.rings,H.pair,fun x y e => (H.old _ _ e).elim (old _ _) (fresh _ _),
    fun x y e => H.apart x (H.dom _ _ e),cost,count⟩,H.carry,H.old,H.support,?_⟩
  rintro x n ⟨w,hw,path|⟨c,hc,len,walk⟩⟩
  · have le : 2*2^d+1 ≤ s*(2*2^d+1) := Nat.le_mul_of_pos_left _ hs
    exact ⟨w,hw,fun i hi => H.old _ _ (path _ hi),(H.steps _ _ path).trans_lt
      ((show 2^d-1 ≤ 2*2^d+1 by omega).trans_lt (le.trans_lt cap))⟩
  · exact ⟨w,hw,fun i hi => H.arcs c hc _ _ (walk i hi),(H.cyclic c hc _ _ len walk).trans_lt cap⟩

/-- The full repeated finite-block and random-mate construction on a single
transferred version with block size m². -/
theorem can_contract (r : Record A m s) (hm : 1024 ≤ m) (hs : s = m^2)
    : CanContract r := by
  have hb : base s = 20*s^3 := rfl
  intro P Q E W t b til p q old fresh free disjoint few size cost V a b' edges
  have mp : 0 < m := by omega
  have sp : 0 < s := hs.symm ▸ pow_pos mp _
  have dom (x y : Tick) (h : P x y) : x ∈ states r := pair_inside r x y (old x y h)
  have ring : Rings r ∅ := ⟨Set.finite_empty,by simp,by simp,by simp,by simp⟩
  let k := (base s)^m
  let init : Stage r P Q E k V a b' 0 :=
    ⟨states r,P,Q,W,∅,V,∅,b,til,Set.Subset.rfl,fun _ h => h,p,q,dom,
      fun x y h => ⟨pair_inside r x y (fresh _ _ h),free _ _ h⟩,fun _ _ h => Or.inl h,
      fun _ _ h => h,by simpa only [pow_zero,mul_one,Nat.add_sub_cancel] using few,
      by simpa only [pow_zero,Nat.sub_self] using atMost_zero (E₀ := E) disjoint,
      cost,ring,by simp [onRing],by simp [onRing],by simp,by simp,fun _ _ h => Or.inl h,
      Finset.Subset.refl _,Finset.empty_subset _,by simp,edges,fun _ h _ no => (no h).elim⟩
  have strips : W.ncard ≤ t := by
    have sub : (fun u => (u,0)) '' W ⊆ locations W := by
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨hu,Nat.zero_le _⟩
    have eq : ((fun u => (u,0)) '' W).ncard = W.ncard :=
      Set.ncard_image_of_injective W (fun _ _ e => (Prod.mk.inj e).1)
    exact eq ▸ (Set.ncard_le_ncard sub til.countable).trans size
  have start : mass init ≤ t+b+r.D.ncard+A.U.ncard := by
    simp only [mass,init,Set.ncard_empty,Nat.add_zero]
    omega
  obtain ⟨H,charge,pending⟩ := iterate_stages sp old fresh init
  have lower : 20*s^2 ≤ base s := by
    rw [hb]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right sp (by decide))
  obtain ⟨roundLimit,price⟩ := step_budget hm hs lower r t b
  have price' : 2*((k+1)*2^(rounds m))*mass H ≤ repack r t b :=
    (Nat.mul_le_mul_left _ (charge.trans (Nat.mul_le_mul_left _ start))).trans price
  have cap : s*(2*2^(rounds m)+1) < base s := hb.symm ▸ cyclic_step_budget hm hs
  exact ⟨⟨H.P,H.Z⟩,stage_result H old fresh sp cap price',H.dropped ∪ H.pending,
    Finset.union_subset H.loss H.pend,stage_loss mp hs H (by omega) pending,fun i hi good =>
      H.kept i hi (fun e => good (Finset.mem_union_left _ e))
        (fun e => good (Finset.mem_union_right _ e))⟩

end Lax610153Proofs.MateRound
