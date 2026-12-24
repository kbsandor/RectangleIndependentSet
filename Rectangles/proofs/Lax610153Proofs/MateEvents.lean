import Lax610153Proofs.MateCore
import Lax610153Proofs.MateTiling
import Lax610153Proofs.MateRound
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

open MateTiling
variable {ι : Type} {x y a b : Tick}

def event (S : Strip) (Q : Lax610153.Walks.System) (a b x y : Tick) :=
  returnsTo S Q x y ∧
    ((a = S.route x S.len ∧ b = other y) ∨ (b = S.route x S.len ∧ a = other y))

def hit (S : Strip) (Q : Lax610153.Walks.System) (a b : Tick) := ∃ x y, event S Q a b x y

theorem event_unique (til : Tiling D P W) (flip : ∀ t ∈ D, other t ∈ D)
    {T : Strip} (hs : S ∈ W) (ht : T ∈ W) {u v : Tick}
    (e : event S Q a b x y) (f : event T Q a b u v) : S = T ∧ x = u := by
  have right : endpoint T v false = other v := by
    simp [endpoint,(til.valid T ht).beginAt v f.1.2.1]
  have unique := endpoint_unique til flip hs ht e.1.1 f.1.1 (s := true) (t := true)
  have wrong := endpoint_unique til flip hs ht e.1.1 f.1.2.1 (s := true) (t := false)
  rcases e.2 with ⟨ax,by'⟩|⟨bx,ay⟩ <;> rcases f.2 with ⟨au,bv⟩|⟨bu,av⟩
  · have q := unique (ax.symm.trans au)
    exact ⟨q.1,q.2.1⟩
  · exact Bool.noConfusion (wrong (ax.symm.trans (av.trans right.symm))).2.2
  · exact Bool.noConfusion (wrong (bx.symm.trans (bv.trans right.symm))).2.2
  · have q := unique (bx.symm.trans bu)
    exact ⟨q.1,q.2.1⟩

noncomputable def events (V : Finset ι) (a b : ι → Tick) (S : Strip)
    (Q : Lax610153.Walks.System) :=
  V.filter fun i => hit S Q (a i) (b i)

theorem all_cores (til : Tiling D P W) (flip : ∀ t ∈ D, other t ∈ D)
    (hs : 0 < s) (old : ∀ a b, P a b → r.P a b)
    (sub : ∀ a b, Q a b → r.P a b) (pair : Paired Q)
    {G : Set (Set Tick)} (chart : Charts (states r) Q G)
    (one : ∀ S ∈ W, ∃ L ∈ G, row S S.len ⊆ L)
    (V : Finset ι) (a b : ι → Tick) :
    ∃ C : Strip → Cycle s, ∃ J : Strip → Set (Set Tick), ∃ bad : Finset ι,
    bad ⊆ V ∧ s*bad.card ≤ V.card ∧
    (∀ S ∈ W, Core S Q (C S) (J S)) ∧
    ∀ i ∈ V, i ∉ bad → ∀ S ∈ W, ∀ x y, event S Q (a i) (b i) x y → saved S (C S) x y := by
  let val := fun S => events V a b S Q
  let empty := fun S : Strip =>
    (⟨∅,S.len+1,fun i x => S.route x i,OrderIso.refl ℝ,fun _ => 0,⟨0,hs⟩⟩ : Cycle s)
  let _ : Nonempty (Cycle s) := ⟨empty ⟨∅,0,fun x _ => x⟩⟩
  have each (S : Strip) (hu : S ∈ W) :
      ∃ C : Cycle s, ∃ J, ∃ bad : Finset ι, Core S Q C J ∧
      s * bad.card ≤ (val S).card ∧ bad ⊆ val S ∧
      ∀ i ∈ V, i ∉ bad → ∀ x y, event S Q (a i) (b i) x y → saved S C x y := by
    by_cases some : ∃ x y, returnsTo S Q x y
    · obtain ⟨x,y,ex⟩ := some
      obtain ⟨L,hL,oneL⟩ := one S hu
      obtain ⟨h,read⟩ := reads_all (til.valid _ hu) old sub pair chart hL oneL ex
      have has (i : ι) (hi : i ∈ val S) : ∃ x y, event S Q (a i) (b i) x y :=
        (Finset.mem_filter.mp hi).2
      choose! start stop test using has
      obtain ⟨C,J,core,bad,inc,loss,keep⟩ := one_core til hu hs read (val S) start
      refine ⟨C,J,bad,core,loss,inc,?_⟩
      intro i hi ok z t evt
      have hV : i ∈ val S := Finset.mem_filter.mpr ⟨hi,z,t,evt⟩
      have eq := (event_unique til flip hu hu evt (test i hV)).2
      subst z
      exact keep i hV ok t evt.1
    · refine ⟨empty S,∅,∅,⟨Set.empty_subset _,rfl,fun _ _ => rfl,
        fun ne => (Set.not_nonempty_empty ne).elim,by simp [empty],by simp [empty],
        by simp [empty],Set.finite_empty,by simp,by simp,?_⟩,by simp,Finset.empty_subset _,?_⟩
      · exact fun x y e => (some ⟨x,y,e⟩).elim
      · exact fun _ _ _ x y e => (some ⟨x,y,e.1⟩).elim
  choose! C J bad data using each
  let F := til.finite.toFinset
  have disjoint : Set.PairwiseDisjoint (↑F) val := by
    intro S hS T hT ne
    have hs' : S ∈ W := by simpa [F] using hS
    have ht' : T ∈ W := by simpa [F] using hT
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,y,e⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨z,t,f⟩ := (Finset.mem_filter.mp hj).2
    exact ne (event_unique til flip hs' ht' e f).1
  have part : F.biUnion val ⊆ V := by
    intro i hi
    obtain ⟨S,_,e⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp e).1
  have loss : s*(F.biUnion bad).card ≤ V.card := by
    calc
      _ ≤ s * ∑ S ∈ F, (bad S).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ ∑ S ∈ F, (val S).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun S hS => (data S (by simpa [F] using hS)).2.1
      _ = (F.biUnion val).card := (Finset.card_biUnion disjoint).symm
      _ ≤ V.card := Finset.card_le_card part
  refine ⟨C,J,F.biUnion bad,?_,loss,fun S hS => (data S hS).1,?_⟩
  · intro i hi
    obtain ⟨S,hS,h⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp ((data S (by simpa [F] using hS)).2.2.1 h)).1
  · intro i hi ok S hS x y e
    exact (data S hS).2.2.2 i hi
      (fun h => ok (Finset.mem_biUnion.mpr ⟨S,by simpa [F],h⟩)) x y e

end Lax610153Proofs.MateRound
