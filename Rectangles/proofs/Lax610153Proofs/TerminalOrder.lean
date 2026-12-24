import Lax610153Proofs.EventOrder
import Lax610153Proofs.MarkerBoxes
import Lax610153Proofs.MarkerFrontier
import Lax610153Proofs.TerminalSides
import Lax610153Proofs.OverlaySurvivors
import Lax610153Proofs.MarkEvents
import Lax610153.Overlay

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Spines Lax610153.Slabs Lax610153.Levels Lax610153.Overlay
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (base Record)
variable {ι : Type} {B : Cell} {S : ι → Segment} {m s d G : ℕ}
variable {k l : Level S B m s} {H : Memory} {D : Stage ι s}
variable {X Y : Sheet m s} {F : Finset Segment} {v : Fin m} {i j : Index s}
variable {P T : Region}

open Lax610153.Extensions Lax610153.Combs
variable {V : Finset ι}

/-- Pick a point of each tiny box in the prescribed strip, avoiding the
excluded lines. The point need not belong to the segment. -/
theorem marker_events (hs : 0 < s) (h : presents k.book X) (hi : i ∈ members X v)
    (sub : P ⊆ zone k.A i) {H : ι → Box ℝ}
    (ok : ∀ a ∈ V, proper (H a) ∧ boxSet (H a) ⊆ interior P) :
    ∃ t : ι → ℝ, ∀ a ∈ V, (boxSet (H a) ∩ frontier (portion k.A i (t a))).Nonempty := by
  obtain ⟨Z,count,event⟩ := mark_events hs h v
  obtain ⟨cover,apart⟩ := whole_partition h v
  have inFrame : zone k.A i ⊆ boxSet B := by
    rw [← cover]
    exact fun _ mem => Set.mem_iUnion₂.mpr ⟨i,hi,mem⟩
  have one (a) (ha : a ∈ V) : ∃ t, (boxSet (H a) ∩ frontier (portion k.A i t)).Nonempty := by
    obtain ⟨x,hx,h1,h2⟩ := generic_open_point isOpen_interior (box_open_nonempty (ok a ha).1) count
    have mem := interior_subset hx
    have current := interior_mono sub ((ok a ha).2 mem)
    obtain ⟨j,hj,hxj,t,hxt⟩ := event x (interior_mono inFrame current) h1 h2
    have same : i = j := by
      by_contra diff
      exact Set.disjoint_left.mp (apart hi hj diff) current hxj
    subst j
    exact ⟨t,x,mem,hxt⟩
  choose! t hit using one
  exact ⟨t,hit⟩

/-- Lines 934–950, using nearby generic markers instead of constrained
representatives. The cost includes boxes crossing a supporting line,
even at simultaneous events or on clamping lines. -/
theorem terminal_order (hs : 0 < s) (h : presents k.book X) (hi : i ∈ members X v)
    (price : limits S k.q.free k.A d) (sub : P ⊆ zone k.A i)
    (input : Free S V B) (inside : ∀ a ∈ V, points (S a) ⊆ interior P)
    (classified : ∀ a ∈ V, (∃ b ∈ k.q.free, S b = S a) ∨
      (∃ j, protectedAt k.book X v j ∧ j.bar = S a)) :
    ∃ (t : ι → ℝ) (T : ι → Finset ι),
      (∀ a ∈ V, T a ⊆ V ∧ a ∈ T a) ∧
      (∀ a ∈ V, ∀ b ∈ V, (T a ⊆ T b ∧ portion k.A i (t a) ⊆ portion k.A i (t b)) ∨
        (T b ⊆ T a ∧ portion k.A i (t b) ⊆ portion k.A i (t a))) ∧
      (∀ a ∈ V, ∀ b ∈ V, a ≠ b → b ∉ T a ∨ a ∉ T b) ∧
      (∀ a ∈ V, ∃ E : Finset ι, E.card ≤ (10+168*(d+2))*((s+1)*(base s)^m) ∧
        ∀ b ∈ V, b ∉ E →
          (b ∈ T a → points (S b) ⊆ interior (portion k.A i (t a))) ∧
          (b ∉ T a → Disjoint (points (S b)) (portion k.A i (t a)))) := by
  obtain ⟨H,ok,hx,hy⟩ := marker_boxes input inside
  obtain ⟨t,event⟩ := marker_events hs h hi sub (V := V) (H := H)
    (fun a ha => ⟨(ok a ha).1,(ok a ha).2.1⟩)
  obtain ⟨_,_,comparable,geom,_⟩ := whole_geometry hs h hi
  obtain ⟨T,mem,nested,diff,status⟩ := order_events V (fun a => portion k.A i (t a))
    (fun _ _ _ _ => comparable _ _)
  refine ⟨t,T,mem,nested,diff,?_⟩
  intro a ha
  obtain ⟨F,fin,size,_,eq⟩ := sweep_boxes k.book (prefix_state h hi (t a))
    ((strip_intervals hs h hi).2 (t a))
  change portion k.A i (t a) = _ at eq
  obtain ⟨E,cost,clear⟩ := marker_frontier V H hx hy F fin
  rw [← eq] at clear
  obtain ⟨R,num,safe⟩ := terminal_prefix_losses hs h hi price (t a)
  let J := V.filter (fun b => S b ∈ R)
  refine ⟨E ∪ J,?_,?_⟩
  · refine (Finset.card_union_le E J).trans ((Nat.add_le_add
      (cost.trans (Nat.mul_le_mul_left 4 size)) ((original_charges input R).trans num)).trans ?_)
    exact le_of_eq (by ring)
  intro b hb no
  obtain ⟨x,inH,atB⟩ := event b hb
  have clean : S b ∉ R := fun hit => no (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,hit⟩))
  exact marker_decision (region_isClosed (geom (t b)).1) (ok b hb).2.2 inH atB
    (status a ha b hb) (clear b hb (fun hit => no (Finset.mem_union_left _ hit)))
    (safe _ clean (classified b hb))

end Lax610153Proofs
