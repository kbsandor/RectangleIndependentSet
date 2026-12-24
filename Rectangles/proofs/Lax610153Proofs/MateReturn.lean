import Lax610153Proofs.ChartTimes
import Lax610153Proofs.WholeBlocks
import Lax610153Proofs.FamilyTransfer
import Lax610153Proofs.ClockBand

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

theorem start_row (p : Lax610153.Strips.Path P S) : row S 0 = S.start := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change S.route y 0 ∈ S.start
    rw [p.beginAt y hy]
    exact hy
  · intro h
    exact ⟨x,h,p.beginAt x h⟩

theorem start_band (p : Lax610153.Strips.Path P S) : Band S.start :=
  start_row p ▸ p.interval 0 (Nat.zero_le _)

theorem same_start (p : Lax610153.Strips.Path P S) {x y : Tick} (hx : x ∈ S.start)
    (hy : y ∈ S.start) (eq : time x = time y) : x = y := by
  have a := (start_band p).fixed _ hx _ hy
  exact Prod.ext (Prod.ext a.1 eq) a.2

theorem coord_eq (til : Tiling D P W) {T : Strip} (hu : S ∈ W) (hv : T ∈ W)
    {x y : Tick} (hx : x ∈ S.start) (hy : y ∈ T.start) {i j : ℕ} (hi : i ≤ S.len)
    (hj : j ≤ T.len) (eq : (S.route x i).1 = (T.route y j).1) :
    S = T ∧ i = j ∧ x = y := by
  have h := (til.rows (S.route x i) (til.inside S hu i hi ⟨x,hx,rfl⟩)).unique
    (y₁ := (S,i)) (y₂ := (T,j)) ⟨⟨hu,hi⟩,x,hx,rfl⟩ ⟨⟨hv,hj⟩,y,hy,eq.symm⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  obtain ⟨c,clk,read⟩ := (til.valid S hu).transport i hi
  have times : time (S.route x i) = time (S.route y i) := congrArg Prod.snd eq
  rw [read x hx,read y hy] at times
  exact ⟨rfl,rfl,same_start (til.valid S hu) hx hy
    (clk.mono.elim (fun f => f.injective times) (fun f => f.injective times))⟩

def returnsTo (S : Strip) (Q : Lax610153.Walks.System) (x y : Tick) :=
  x ∈ S.start ∧ y ∈ S.start ∧ Q (S.route x S.len) (other y)

def span (S : Strip) (h : ℝ ≃o ℝ) := (time '' S.start) ∩ h ⁻¹' (time '' S.start)

theorem span_interval (p : Lax610153.Strips.Path P S) (h : ℝ ≃o ℝ) :
    (span S h).OrdConnected := by
  have c := time_band (start_band p)
  exact c.inter (c.preimage_mono h.monotone)

def readsAll (S : Strip) (Q : Lax610153.Walks.System) (h : ℝ ≃o ℝ) :=
  ∀ x ∈ S.start, ∀ y ∈ S.start, Q (S.route x S.len) (other y) ↔ h (time x) = time y

/-- A chart on the last end suffices. The return target can lie outside
the strip, but the spelling and its clock extend across the entire end. -/
theorem reads_all (p : Lax610153.Strips.Path P S) (old : ∀ a b, P a b → r.P a b)
    (sub : ∀ a b, Q a b → r.P a b) (pair : Paired Q)
    {G : Set (Set Tick)} (chart : Charts (states r) Q G)
    {L : Set Tick} (hL : L ∈ G) (one : row S S.len ⊆ L)
    {x y : Tick} (e : returnsTo S Q x y) :
    ∃ h : ℝ ≃o ℝ, readsAll S Q h := by
  have hit (a : Tick) (ha : a ∈ S.start) : ∃ b, Q (S.route a S.len) (other b) := by
    by_contra! none
    have st : stop Q (S.route a S.len) := by
      intro t
      simpa only [other_other] using none (other t)
    exact (chart.status L hL _ (one ⟨a,ha,rfl⟩) _ (one ⟨x,e.1,rfl⟩)).mp st _ e.2.2
  choose! dest has using hit
  have same (a : Tick) (ha : a ∈ S.start) : sameCopy y (dest a) := by
    have h := chart.arrive L hL _ (one ⟨x,e.1,rfl⟩) _ (one ⟨a,ha,rfl⟩) _ _ e.2.2 (has a ha)
    exact ⟨h.1,by simpa [other] using h.2⟩
  let run := fun a i => if i ≤ S.len then S.route a i else dest a
  have starts (a : Tick) (ha : a ∈ S.start) : run a 0 = a := by simp [run,p.beginAt a ha]
  have ends (a : Tick) : run a (S.len+1) = dest a := by simp [run]
  have walks (a : Tick) (ha : a ∈ S.start) : follows r.P (S.len+1) (run a) := by
    intro i hi
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with less|rfl
    · rw [show run a i = S.route a i from if_pos less.le,
        show run a (i+1) = S.route a (i+1) from if_pos (Nat.succ_le_of_lt less)]
      exact old _ _ ((p.trace a ha).1 i less)
    · simpa [run] using sub _ _ (has a ha)
  have back : sameCopy (run x 0) (run x (S.len+1)) := by
    rw [starts x e.1,ends]
    have xy := (start_band p).fixed _ e.1 _ e.2.1
    exact ⟨xy.1.trans (same x e.1).1,xy.2.trans (same x e.1).2⟩
  obtain ⟨h,_,read⟩ := return_extension r _ _ (walks x e.1) back
  refine ⟨h,?_⟩
  intro a ha b hb
  have sameRun (i : ℕ) (_ : i ≤ S.len+1) : sameCopy (run x i) (run a i) := by
    by_cases hi : i ≤ S.len
    · simp only [run,if_pos hi]
      exact (p.interval i hi).fixed _ ⟨x,e.1,rfl⟩ _ ⟨a,ha,rfl⟩
    · simp only [run,if_neg hi]
      exact ⟨(same x e.1).1.symm.trans (same a ha).1,(same x e.1).2.symm.trans (same a ha).2⟩
  have readA := read _ (walks a ha) sameRun
  rw [starts a ha,ends] at readA
  change h (time a) = time (dest a) at readA
  rw [readA]
  constructor
  · intro link
    have eq := pair.matching.1 _ _ _ (has a ha) link
    have times := congrArg time eq
    exact times
  · intro eq
    have yb := (start_band p).fixed _ e.2.1 _ hb
    have eb : dest a = b := Prod.ext (Prod.ext ((same a ha).1.symm.trans yb.1) eq)
      ((same a ha).2.symm.trans yb.2)
    rw [← eb]
    exact has a ha

end Lax610153Proofs.MateRound
