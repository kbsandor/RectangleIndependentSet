import Lax610153.GroupSweep
import Lax610153Proofs.InitialSlab
import Lax610153Proofs.MarkEvents
import Lax610153Proofs.CellLinked
import Lax610153Proofs.CorrectionCost

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Groups Lax610153.Spines Lax610153.Levels Lax610153.Predecessor
open Lax610153.GroupSweep Lax610153.SweepCharges Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Strips Lax610153.RowAccounting
open Lax610153.Versions (base)
open scoped Classical

/-- With one path row and no cyclic strips, the initial frame is one group.
The existing strip prefixes give its sweep and the free-segment cut charge. -/
theorem pack_start {ι : Type} {B : Cell} {S : ι → Segment} {m s d : ℕ}
    {k : Level S B m s} {X : Sheet m s}
    (size : proper B) (hs : 0 < s) (hd : 1 ≤ d) (h : presents k.book X) (v : Fin m)
    (single : (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1)
    (price : limits S k.q.free k.A d) {K : ℕ}
    (cap : 512*((s+1)*(base s)^m)^2 ≤ K) (charge : 506*((s+1)*(base s)^m) ≤ K) :
    Packed B S k.q.free K d {boxSet B} := by
  obtain ⟨i,member,frame⟩ := initial_frame_strip hs h single
  have hi : i ∈ members X v := by simp [member]
  obtain ⟨geometry,_,order,prefixData,_⟩ := whole_geometry hs h hi
  let n := (s+1)*(base s)^m
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos _) (pow_pos (by unfold base; positivity) _)
  have boundFrame : sides (boxSet B) ≤ K := (box_sides_le_eight B).trans (by
    have one : 1 ≤ n^2 := pow_pos hn _
    change 512*n^2 ≤ K at cap
    omega)
  have data : Swept S k.q.free K d (boxSet B) := by
    refine ⟨frame ▸ geometry,boundFrame,Set.range (portion k.A i),?_,?_,?_,?_⟩
    · rintro R ⟨t,rfl⟩
      refine ⟨(prefixData t).1, (portion_subset h hi t).trans frame.le, (prefixData t).2.trans ?_⟩
      change 512*n^2 ≤ K at cap
      exact (Nat.mul_le_mul_right _ (by decide : 32 ≤ 512)).trans cap
    · rintro R ⟨t,rfl⟩ T ⟨u,rfl⟩
      exact order t u
    · obtain ⟨Z,finite,event⟩ := mark_events hs h v
      refine ⟨Z,finite,?_⟩
      intro p hp hx hy
      obtain ⟨j,hj,_,t,hit⟩ := event p hp hx hy
      rw [member] at hj
      obtain rfl := Set.mem_singleton_iff.mp hj
      exact ⟨_,Set.mem_range_self t,hit⟩
    · rintro R ⟨t,rfl⟩
      obtain ⟨J,card,safe⟩ := free_sides k.book price (prefix_state h hi t)
        ((strip_intervals hs h hi).2 t)
      have ratio : 168*(d+2) ≤ 506*d := by omega
      have bound : 168*(d+2)*n ≤ K*d := calc
        _ ≤ (506*d)*n := Nat.mul_le_mul_right _ ratio
        _ = (506*n)*d := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ charge
      exact ⟨J,card.trans bound,fun a ha hnJ => safe a hnJ ha⟩
  refine ⟨?_,?_,by simp,?_,?_⟩
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    exact data
  · intro P hp
    obtain rfl := Finset.mem_singleton.mp hp
    obtain ⟨x,hx⟩ := box_open_nonempty size
    refine ⟨⟨x,hx⟩, ?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · intro P hp Q hq different
    exact (different ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
  · intro a ha
    refine ⟨boxSet B,Finset.mem_singleton_self _,?_⟩
    rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
    exact k.recorded.valid.input.inside a ha

end Lax610153Proofs
