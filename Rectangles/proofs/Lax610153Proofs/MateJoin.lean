import Lax610153Proofs.MateRound
import Lax610153Proofs.MateTilingFinish
import Lax610153Proofs.MateWalk

namespace Lax610153Proofs.MateRound

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Strips Lax610153.Bands Lax610153.BandMaps Lax610153.Orientation
open Lax610153.Predecessor Lax610153.Availability
open Lax610153.Versions (Record)
open Lax610153Proofs
open scoped Classical

private theorem pair_join {P X : System} (p : Paired P) (q : Paired X)
    (free : ∀ x y, X x y → stop P x) : Paired (fun x y => P x y ∨ X x y) := by
  have reverse (x y) : P x y ∨ X x y → P y x ∨ X y x :=
    fun h => h.imp (p.reverse x y) (q.reverse x y)
  have unique (x y z) (a : P x y ∨ X x y) (b : P x z ∨ X x z) : y = z := by
    rcases a with a | a <;> rcases b with b | b
    · exact p.matching.1 x y z a b
    · exact (free x z b y a).elim
    · exact (free x y a z b).elim
    · exact q.matching.1 x y z a b
  exact ⟨reverse, ⟨unique, fun x y z a b => unique x y z (reverse y x a) (reverse z x b)⟩,
    fun x h => h.elim (p.different x) (q.different x)⟩

/-- One simultaneous end-choice round joins at least a quarter of the
given return events. The number of strips and the remaining domain
cost grow by a fixed factor, independent of the old path lengths. -/
theorem mate_join {B : Cell} {A : Source B} {m s t k : ℕ} {ι : Type}
    (r : Record A m s) {D : Set Tick} {P Q : System} {W : Set Strip}
    (tiling : Tiling D P W) (subD : D ⊆ states r) (p : Paired P) (q : Paired Q)
    (subP : ∀ x y, P x y → r.P x y) (subQ : ∀ x y, Q x y → r.P x y)
    (insideP : ∀ x y, P x y → x ∈ D)
    (freeQ : ∀ x y, Q x y → x ∈ MateTiling.endDomain D P)
    (flip : ∀ x ∈ D, other x ∈ D) (cost : domainCost Q t)
    (few : short P k) (V : Finset ι) (a b : ι → Tick)
    (edges : ∀ i ∈ V, Q (a i) (b i)) (apart : ∀ i ∈ V, separated W (a i) (b i)) :
    ∃ (X Y : System) (W' : Set Strip) (t' : ℕ) (R : Finset ι),
      let P' : System := fun x y => P x y ∨ X x y
      (∀ x y, X x y → Q x y) ∧ (∀ x y, Y x y → Q x y) ∧ MateWalk.noJourney P X ∧
      Paired P' ∧ Paired Y ∧ (∀ x y, Y x y → stop P' x) ∧ short P' (2*k+1) ∧
      Tiling D P' W' ∧ domainCost Y t' ∧
      W'.ncard + t' ≤ 100000*(W.ncard+t+r.D.ncard+A.U.ncard) ∧
      R ⊆ V ∧ 4*R.card ≤ 3*V.card ∧
      (∀ i ∈ R, Y (a i) (b i)) ∧ (∀ i ∈ V, i ∉ R → X (a i) (b i)) := by
  obtain ⟨f, quarter⟩ := choose_ends V a b tiling.finite apart
  let X : System := fun x y => Q x y ∧ selected W f x y
  let Y : System := fun x y => Q x y ∧ ¬ selected W f x y
  let P' : System := fun x y => P x y ∨ X x y
  let K := 2*((24*(t+2*r.D.ncard)+6*A.U.ncard) + (24*W.ncard+6*A.U.ncard))
  have costs : Paired X ∧ Paired Y ∧ domainCost X K ∧ domainCost Y K :=
    selection_cost subD tiling q subQ cost f
  obtain ⟨pairX, pairY, costX, costY⟩ := costs
  have no : MateWalk.noJourney P X :=
    MateWalk.no_journey_of_tiling p tiling (choose := f) (fun _ _ h => h.2)
  have pairNew : Paired P' := pair_join p pairX (fun x y h => (freeQ x y h.1).2)
  have restFree (x y) (h : Y x y) : stop P' x := by
    intro z link
    rcases link with old | new
    · exact (freeQ x y h.1).2 z old
    · have eq := q.matching.1 x y z h.1 new.1
      exact h.2 (eq.symm ▸ new.2)
  have countEq (n : ℕ) (walk : ℕ → Tick) :
      (MateWalk.indices (fun _ _ => True) walk n).card = n := by
    have all (i : ℕ) : newAt (fun _ _ => True) walk i := Or.inl trivial
    have eq : (Finset.range n).filter (newAt (fun _ _ => True) walk) = Finset.range n :=
      Finset.filter_true_of_mem (fun i _ => all i)
    rw [MateWalk.indices, eq, Finset.card_range]
  have countAll : MateWalk.atMost P (fun _ _ => True) k := by
    intro n walk followsWalk
    exact (countEq n walk).symm ▸ few n walk followsWalk
  have nextFew : short P' (2*k+1) := by
    intro n walk followsWalk
    exact (countEq n walk) ▸ MateWalk.mate_step_bound no countAll n walk followsWalk
  obtain ⟨W', tiling', countW⟩ := MateTiling.mate_tiling r tiling subD p pairX subP
    (fun x y h => subQ x y h.1) insideP (fun x y h => freeQ x y h.1)
    flip costX no nextFew
  let joined := V.filter (fun i => selected W f (a i) (b i))
  let R := V \ joined
  have counts : R.card + joined.card = V.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  refine ⟨X,Y,W',K,R,fun _ _ h => h.1,fun _ _ h => h.1,no,pairNew,pairY,restFree,
    nextFew,tiling',costY,?_,Finset.sdiff_subset,?_,?_,?_⟩
  · dsimp [K] at countW ⊢
    omega
  · change V.card ≤ 4*joined.card at quarter
    omega
  · intro i hi
    obtain ⟨inV,notJoined⟩ := Finset.mem_sdiff.mp hi
    exact ⟨edges i inV, fun chosen => notJoined (Finset.mem_filter.mpr ⟨inV,chosen⟩)⟩
  · intro i hi notRest
    refine ⟨edges i hi,?_⟩
    by_contra notChosen
    exact notRest (Finset.mem_sdiff.mpr ⟨hi,fun mem => notChosen (Finset.mem_filter.mp mem).2⟩)

end Lax610153Proofs.MateRound
