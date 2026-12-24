import Lax610153Proofs.MateTarget
import Lax610153Proofs.MateLoss
import Lax610153Proofs.MateAttach
import Lax610153Proofs.MateRound
import Lax610153Proofs.ReadingMatch
import Lax610153Proofs.KeepTeeth
import Lax610153Proofs.EncodedDisjoint
import Lax610153.MixedUpdate
import Lax610153Proofs.CarryLoss
import Lax610153Proofs.UsableEnds

namespace Lax610153Proofs.MateRound
open Lax610153.Definitions Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.CycleDivision
open Lax610153.StripFamily Lax610153.Paths Lax610153.Copies
open Lax610153.Spines Lax610153.Combs Lax610153.Subdivision Lax610153.Refinement
open Lax610153.Transfer Lax610153.Update Lax610153.Versions Lax610153.StripBounds
open Lax610153.Strips Lax610153.WindowTests Lax610153.Deletions Lax610153.Required
open Lax610153.MixedCost Lax610153.Extensions
open scoped BigOperators Classical

variable {B : Cell} {A T : Source B} {m s : ℕ}

open Lax610153.MixedUpdate
variable {r : Record A m s} {u : Record T m s}
variable {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {q t : State ι} {d z : ℕ}
variable {R : Fin m → Layer s}

private theorem mate_charge (step : GeometricStep S t d G T H J K) (marks : A.M ⊆ T.M)
    {N : Fin m → Layer s}
    (retained : ∀ v j, represented A r.R (protectedPairs (R v)) j → j ∉ discarded T →
      represented T u.R (protectedPairs (N v)) j)
    (finite : ∀ v, (losses A T u.R (fun i => protectedPairs (N i)) v).Finite)
    (spent : s * (∑ v, (losses A T u.R (fun i => protectedPairs (N i)) v).ncard) ≤
      (4*s) * (q.free \ t.free).card) :
    s * (∑ v, missingPairs u N v) ≤
      s * (∑ v, missingPairs r R v) + (4*s) * (q.free \ t.free).card +
        (s*m*64)*T.M.ncard := by
  obtain ⟨discardedFinite,discardedBound⟩ := discarded_count step
  let lost (v : Fin m) := (losses A T u.R (fun i => protectedPairs (N i)) v).ncard
  have each (v : Fin m) : missingPairs u N v ≤ missingPairs r R v + lost v + 64*T.M.ncard := by
    let earlier : Set Rod := {j ∈ A.D \ A.M | ¬represented A r.R (protectedPairs (R v)) j}
    let missing : Set Rod := {j ∈ T.D \ T.M | ¬represented T u.R (protectedPairs (N v)) j}
    let freshLoss := losses A T u.R (fun i => protectedPairs (N i)) v
    have earlierFinite : earlier.Finite := A.plan.diagram.finite.subset (fun _ h => h.1.1)
    have inclusion : missing ⊆ (earlier ∪ freshLoss) ∪ discarded T := by
      intro j hj
      by_cases gone : j ∈ discarded T
      · exact Or.inr gone
      by_cases before : j ∈ A.D
      · exact Or.inl (Or.inl ⟨⟨before,fun oldMark => hj.1.2 (marks oldMark)⟩,
          fun representedBefore => hj.2 (retained v j representedBefore gone)⟩)
      · exact Or.inl (Or.inr ⟨⟨hj.1,before,gone⟩,hj.2⟩)
    calc
      missing.ncard ≤ ((earlier ∪ freshLoss) ∪ discarded T).ncard :=
        Set.ncard_le_ncard inclusion ((earlierFinite.union (finite v)).union discardedFinite)
      _ ≤ (earlier ∪ freshLoss).ncard + (discarded T).ncard := Set.ncard_union_le _ _
      _ ≤ earlier.ncard + lost v + 64*T.M.ncard :=
        Nat.add_le_add (Set.ncard_union_le _ _) discardedBound
  have total : (∑ v, missingPairs u N v) ≤
      (∑ v, missingPairs r R v) + (∑ v, lost v) + m*(64*T.M.ncard) := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      (Finset.sum_le_sum (s := Finset.univ) (fun v _ => each v))
  calc
    _ ≤ s * ((∑ v, missingPairs r R v) + (∑ v, lost v) + m*(64*T.M.ncard)) :=
      Nat.mul_le_mul_left _ total
    _ = s*(∑ v, missingPairs r R v) + s*(∑ v, lost v) + (s*m*64)*T.M.ncard := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left spent _) _

/-- Recombine the independent finite-block contractions with the intact
transferred cycles, and carry the common walk and loss bounds to the next scale. -/
theorem mate_update (step : GeometricStep S t d G T H J K)
    (pr : Progress q t G H J K r u) (hm : 0 < m) (hs : 2 ≤ s)
    (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (t.free : Set ι)))
    (h : valid r R z) (can : CanContract u) :
    ∃ N, Updated q t r u (change G J r.R u.R) (fresh G H K u.R) R N
      (nextSize r u z (links G).ncard (meetings G H).ncard) := by
  let F := change G J r.R u.R
  let E := fresh G H K u.R
  let a := (links G).ncard
  let e := (meetings G H).ncard
  let X : ListOfWalks m := fun v => certified (R v)
  have pos : 0 < s := by omega
  have hb : 0 < base s := Nat.mul_pos (by decide) (pow_pos pos _)
  obtain ⟨D,division⟩ := family_divide step pr pos h
  let U := fun v => active (R v) F (D v)
  let Z := fun v => frozen F (D v)
  have div (v : Fin m) : Division (R v).rings F (D v) := (division v).1
  have savedRows (v : Fin m) := frozen_rings step pr (h.1 v).cycles (div v)
  have oldData (v : Fin m) := transferred_paths step pr pos h v (div v) (division v).2
  choose W til price using fun v => (oldData v).2
  have common : Paired (joined F r.P E) := pr.common ▸ u.pairs
  have dis : ∀ x y z, F x y → (E y z ∨ E z y) → False := encoded_disjoint step pr.bounded
  have mf : PartialMatching F := pr.bounded.transfer
  have pairs (v : Fin m) : Paired (U v) := (active_pair (h.1 v) (div v)).1
  have sub (v : Fin m) : ∀ x y, U v x y → r.P x y := (active_pair (h.1 v) (div v)).2
  have pure (v : Fin m) := moved_matching mf (pairs v)
  have lift (v : Fin m) : ∀ n x y, 0 < n → journey (moved F (U v)) n x y →
      ∃ t, F t x ∧ X v t n :=
    active_lift (h.1 v) (div v) mf pr.bounded.positions pr.projection
  obtain ⟨p,w,len,ties⟩ := indexed_lengths hm hb h.2 F U
  have inc (v : Fin m) (x y : Tick) (xy : prior F E U w v x y) : u.P x y := by
    rw [pr.common]
    exact (prior_match common pairs sub w v).2.2.2.1 _ _ xy
  let b := newSize u e W
  obtain ⟨Y₀, split, splitPrice, wins⟩ := active_scores u pure len ties lift W til
  have freshSub (x y : Tick) (xy : E x y) : u.P x y := by
    rw [pr.common]
    exact Or.inr (Or.inl xy)
  obtain ⟨both, included, cost⟩ := fresh_domain u step freshSub
  have right (v : Fin m) : domainCost (newly E w v) b := by
    obtain ⟨B₀, fin, le, hz⟩ := omitted_domains u both included cost split wins v
    refine ⟨B₀, fin, le.trans ?_, hz⟩
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left splitPrice _)
  let Y : ListOfWalks m := fun v x n => ∃ a, a 0 = x ∧ inRing (Z v) n a
  let Good : Fin m → Layer s → Prop := fun v N =>
    Ready u N (nextSize r u z a e) ∧
    (∀ x y, moved F (protectedPairs (R v)) x y → protectedPairs N x y) ∧
    ∀ x n, certified N x n →
      (∃ t, t 0 = x ∧ follows (prior F E U w v) n t ∧
        ((Finset.range n).filter (newAt E t)).card < base s) ∨ Y v x n
  have construct (v : Fin m) (V : Finset Rod) (left rightEnd : Rod → Tick)
      (vc : V.card ≤ (q.free \ t.free).card)
      (actual : ∀ i ∈ V, newly E w v (left i) (rightEnd i)) :
      ∃ N, Good v N ∧ ∃ bad : Finset Rod, bad ⊆ V ∧
        m*bad.card ≤ 2*(q.free \ t.free).card ∧
        ∀ i ∈ V, i ∉ bad → protectedPairs N (left i) (rightEnd i) := by
    let P := moved F (U v)
    let Q := newly E w v
    let rowCount := (locations (W v)).ncard
    have eFresh {x y : Tick} (edge : Q x y) : E x y ∨ E y x :=
      edge.imp And.left And.left
    have stopBefore (x y : Tick) (e : Q x y) : stop P x := by
      intro a step
      obtain ⟨x₀,_,transfer,_,_⟩ := step
      exact dis x₀ x y transfer (eFresh e)
    have oldOnly (x y : Tick) (edge : P x y) : ¬(E x y ∨ E y x) := by
      obtain ⟨x₀,_,transfer,_,_⟩ := edge
      exact dis x₀ x y transfer
    have contract := can P Q E (W v) rowCount b (til v) (pure v)
      (prior_match common pairs sub w v).2.1
      (fun x y e => inc v x y (Or.inl e)) (fun x y e => inc v x y (Or.inr e))
      stopBefore oldOnly (oldData v).1 le_rfl (right v)
    obtain ⟨N,ready,⟨bad,subBad,localLoss,kept⟩⟩ := contract V left rightEnd actual
    let M : Layer s := ⟨N.path,N.rings ∪ Z v⟩
    have away (x y : Tick) (xy : P x y ∨ Q x y) : ¬onRing (Z v) x :=
      frozen_away (h.1 v) (div v) pr.bounded.positions dis (xy.imp id eFresh)
    have apart (x : Tick) (hx : onRing N.rings x) : ¬onRing (Z v) x := by
      obtain ⟨a,b,edge,eq⟩ := ready.2.2.2.1 x hx
      rintro ⟨C,hC,t,ht,l,hl,ex⟩
      exact away _ _ edge ⟨C,hC,t,ht,l,hl,ex.trans eq.symm⟩
    have count : (Z v).ncard ≤ divisions r z a := (savedRows v).2.trans (division v).2
    let y := chartSize u (2*rowCount+b) + chartSize u b
    have budget : repack u rowCount b + (Z v).ncard ≤ nextSize r u z a e :=
      (Nat.add_le_add_left count _).trans
        (repack_bound r u a e z W price v y (((base s)^m+2)*y) le_rfl le_rfl)
    have protect (x y : Tick) (xy : protectedPairs N x y) : protectedPairs M x y := by
      rcases xy with old | ⟨C,hC,edge⟩
      · exact Or.inl old
      · exact Or.inr ⟨C,Or.inl hC,edge⟩
    refine ⟨M,⟨rejoin_ready ready.1 (savedRows v).1 apart
      (fun x y xy => away x y (ready.2.2.1 x y xy)) budget,?_,?_⟩,
      bad,subBad,localLoss.trans (Nat.mul_le_mul_left _ vc),
      fun i iV good => protect _ _ (kept i iV good)⟩
    · intro x y transfer
      rcases protect_transfer (div v) mf transfer with before | ⟨C,hC,edge⟩
      · exact protect _ _ (ready.2.1 _ _ before)
      · exact Or.inr ⟨C,Or.inr hC,edge⟩
    · rintro x n ⟨a,origin,path | ⟨C,hC | hC,cap,walk⟩⟩
      · exact Or.inl (ready.2.2.2.2 _ _ ⟨a,origin,Or.inl path⟩)
      · exact Or.inl (ready.2.2.2.2 _ _ ⟨a,origin,Or.inr ⟨C,hC,cap,walk⟩⟩)
      · exact Or.inr ⟨a,origin,C,hC,cap,walk⟩
  obtain ⟨N,good,finite,loss⟩ :=
    mate_actual_losses hm prev keep marks teeth step u.R w Good construct
  have frozenLift : ∀ v x n, 0 < n → Y v x n →
      ∃ a b, a 0 = x ∧ follows u.P n a ∧ (∀ i < n, ∃ t, F t (a i)) ∧ F b x ∧ X v b n := by
    rintro v x n hn ⟨t,rfl,go⟩
    obtain ⟨depart,b,fb,cert⟩ := frozen_walk (div v) pr.projection mf hn go
    obtain ⟨C,hC,_,walk⟩ := go
    exact ⟨t,b,rfl,fun i hi => (savedRows v).1.sub C hC _ _ (walk i hi),depart,fb,cert⟩
  have bound := frozen_invariant hb h.2 mf len u.pairs pure inc dis lift frozenLift
  have fit : invariant (base s) (fun v => certified (N v)) := by
    intro x n V ne run
    exact bound x n V ne (fun v hv => (good v).2.2 x n (run v hv))
  have kept := carry_retained step keep marks (fun v => (good v).2.1)
  have spent : s * (∑ v, (losses A T u.R (fun i => protectedPairs (N i)) v).ncard) ≤
      (4*s) * (q.free \ t.free).card :=
    (Nat.mul_le_mul_left _ loss).trans_eq (by ring)
  exact ⟨N,⟨⟨fun v => (good v).1,fit⟩,
    ⟨D,p,w,div,len,ties,usable_end R D h.1 div mf pr.bounded.positions pr.projection dis len⟩,
    fun v => (good v).2.1,kept,finite,spent,mate_charge step marks kept finite spent⟩⟩

end Lax610153Proofs.MateRound
