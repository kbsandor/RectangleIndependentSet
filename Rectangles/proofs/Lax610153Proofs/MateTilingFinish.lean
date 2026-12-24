import Lax610153Proofs.MateTiling
import Lax610153Proofs.MateTilingStart

namespace Lax610153Proofs.MateTiling

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Strips Lax610153.Bands Lax610153.BandMaps Lax610153.Orientation
open Lax610153.Schedules Lax610153.ItineraryWindows Lax610153.Copies
open Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153Proofs
open scoped Classical

private theorem paired_join {P Q : System} (p : Paired P) (q : Paired Q)
    (free : ∀ x y, Q x y → stop P x) : Paired (fun x y => P x y ∨ Q x y) := by
  have reverse (x y) : P x y ∨ Q x y → P y x ∨ Q y x :=
    fun h => h.imp (p.reverse x y) (q.reverse x y)
  have funlike (x y z) (a : P x y ∨ Q x y) (b : P x z ∨ Q x z) : y = z := by
    rcases a with a | a <;> rcases b with b | b
    · exact p.matching.1 x y z a b
    · exact (free x z b y a).elim
    · exact (free x y a z b).elim
    · exact q.matching.1 x y z a b
  exact ⟨reverse, ⟨funlike, fun x y z a b => funlike x y z (reverse y x a) (reverse z x b)⟩,
    fun x h => h.elim (p.different x) (q.different x)⟩

private theorem one_end_of_no_journey {D : Set Tick} {P Q : System} {W : Set Strip}
    (tiling : Tiling D P W) (p : Paired P) (q : Paired Q)
    (flip : ∀ x ∈ D, other x ∈ D)
    (no : ∀ x y a b n, Q a x → Q y b → ¬journey P n (other x) y) :
    ∀ u ∈ W, ∀ x ∈ u.start, ∀ side,
      ¬stop Q (endpoint u x side) → stop Q (endpoint u x (!side)) := by
  intro u hu x hx side active y bad
  let a := endpoint u x side
  let b := endpoint u x (!side)
  have one : ({a} : Set Tick) ⊆ (fun x => endpoint u x side) '' u.start := by
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact ⟨x,hx,rfl⟩
  obtain ⟨trace, last⟩ := (end_run_data tiling p flip hu side one).1 a (Set.mem_singleton _)
  have walk := follows_journey trace.1
  have flipEdge : endFlip W a b := ⟨u,hu,x,hx,side,rfl,rfl⟩
  rw [route_zero, last, mate_edge (end_flip_paired tiling flip) flipEdge] at walk
  exact no a b _ y u.len (q.reverse _ _ (mate_go active)) bad walk

/-- Simultaneous joins preserve a finite path tiling and increase its
number of strips by only the number of endpoint chart divisions.
The bound is independent of the old path lengths. -/
theorem mate_tiling {B : Cell} {A : Source B} {m s t k : ℕ}
    (r : Record A m s) {D : Set Tick} {P Q : System} {W : Set Strip}
    (tiling : Tiling D P W) (subD : D ⊆ states r)
    (p : Paired P) (q : Paired Q)
    (subP : ∀ x y, P x y → r.P x y) (subQ : ∀ x y, Q x y → r.P x y)
    (insideP : ∀ x y, P x y → x ∈ D)
    (freeQ : ∀ x y, Q x y → x ∈ endDomain D P)
    (flip : ∀ x ∈ D, other x ∈ D) (cost : domainCost Q t)
    (no : ∀ x y a b n, Q a x → Q y b → ¬journey P n (other x) y)
    (few : short (fun x y => P x y ∨ Q x y) k) :
    ∃ W' : Set Strip, Tiling D (fun x y => P x y ∨ Q x y) W' ∧
      W'.ncard ≤ 4*(2*W.ncard + (24*(t + 2*r.D.ncard) + 6*A.U.ncard)) := by
  let R : System := fun x y => P x y ∨ Q x y
  have paired := paired_join p q (fun x y h => (freeQ x y h).2)
  have insideR (x y) (h : R x y) : x ∈ D :=
    h.elim (insideP x y) (fun h => (freeQ x y h).1)
  have sep (x y) (h : R x y) := arc_separate r x y (h.elim (subP x y) (subQ x y))
  have oneEnd := one_end_of_no_journey tiling p q flip no
  obtain ⟨F,H,_,hH,hn,facts,windows⟩ := mate_end_windows r tiling subD p q subQ freeQ flip cost
  let H₀ := {I ∈ H | ∀ x ∈ I, stop Q x}
  let G := (fun I => other '' I) '' H₀
  have finite : H₀.Finite := hH.finite.subset fun _ hi => hi.1
  have flipInj : Function.Injective other := (show Function.Involutive other from other_other).injective
  have shape : Split (startDomain D R) G := by
    refine ⟨⟨finite.image _, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨I, hi, rfl⟩
      have b := hH.band I hi.1
      refine band_image b ?_ id_clock (fun _ _ => rfl)
      intro x hx y hy
      have copy := b.fixed x hx y hy
      exact ⟨copy.1, congrArg Bool.not copy.2⟩
    · rintro _ ⟨I, hi, rfl⟩ _ ⟨J, hj, rfl⟩ ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,same⟩
      have different : I ≠ J := fun e => ne (congrArg (fun U : Set Tick => other '' U) e)
      exact Set.disjoint_left.mp (hH.apart hi.1 hj.1 different) hx (flipInj same ▸ hy)
    · ext x
      constructor
      · rintro ⟨_,⟨I,hi,rfl⟩,y,hy,rfl⟩
        have member : y ∈ endDomain D P := hH.union ▸ Set.mem_sUnion_of_mem hy hi.1
        refine ⟨flip y member.1, ?_⟩
        intro z edge
        rw [other_other] at edge
        exact edge.elim (member.2 z) (hi.2 y hy z)
      · intro hx
        have endpoint : other x ∈ endDomain D P :=
          ⟨flip x hx.1, fun z edge => hx.2 z (Or.inl edge)⟩
        obtain ⟨I, hi, hits⟩ := Set.mem_sUnion.mp (hH.union.symm ▸ endpoint)
        obtain ⟨A, a, _, _, _, _, _, _, inc, _⟩ := windows I hi
        have all (y : Tick) (hy : y ∈ I) : stop Q y :=
          ((facts A a).2.1 _ (inc hits) y (inc hy)).mp (fun z edge => hx.2 z (Or.inr edge))
        exact ⟨other '' I, ⟨I,⟨hi,all⟩,rfl⟩, other x, hits, other_other x⟩
  have spread (K : Set Tick) (hK : K ∈ G) (x : Tick) (hx : x ∈ K) (n : ℕ)
      (trace : complete R n (route R x)) (direction : chosen n (route R x)) :
      Path R ⟨K,n,route R⟩ := by
    obtain ⟨I, hI, rfl⟩ := hK
    obtain ⟨A,hA,B,hB,C,hC,J,hJ,inc,jump,secondJump,_⟩ := windows I hI.1
    obtain ⟨u,hu,side,firstStrip⟩ := (facts A hA).1
    obtain ⟨v,hv,lastSide,secondStrip⟩ := (facts C hC).1
    obtain ⟨n', all, maps⟩ := mate_window_transport tiling p q paired flip oneEnd
      hu hv side lastSide (hH.band I hI.1).nonempty hI.2 (inc.trans firstStrip)
      secondStrip (by
        obtain ⟨c,law,read⟩ := (facts A hA).2.2.1.read
        exact ⟨fun a ha b hb => (facts A hA).2.2.1.fixed a (inc ha) b (inc hb),
          c,law,fun a ha => read a (inc ha)⟩)
      (facts B hB).2.2.2 jump secondJump (facts B hB).2.1
    obtain ⟨y,hy,rfl⟩ := hx
    have length := (path_unique paired trace (all y hy)
      (Nat.zero_le _) (Nat.zero_le _) rfl).2.1
    subst n'
    have localMap (i : ℕ) (hi : i ≤ n) : LocalMap (other '' I) (fun a => route R a i) := by
      obtain ⟨c,clock,read⟩ := (maps i hi).read
      refine ⟨?_,c,clock,?_⟩
      · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
        exact (maps i hi).fixed a ha b hb
      · rintro _ ⟨a,ha,rfl⟩
        exact read a ha
    refine ⟨fun a _ => route_zero R a, ?_, ?_, ?_, fun i hi => (localMap i hi).read⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact all a ha
    · intro a ha
      apply (chosen_congr (fun i hi => (localMap i hi).fixed _ ⟨y,hy,rfl⟩ _ ha)).mp
      exact direction
    · intro i hi
      obtain ⟨c,k,read⟩ := (localMap i hi).read
      have good : other '' I ∈ G := Set.mem_image_of_mem _ hI
      exact band_image (shape.band _ good) (localMap i hi).fixed k read
  obtain ⟨W', tiling', bound⟩ := tiling_from_start_bands paired sep few insideR flip shape spread
  have nG : G.ncard ≤ H.ncard :=
    (Set.ncard_image_le finite).trans (Set.ncard_le_ncard (fun _ h => h.1) hH.finite)
  exact ⟨W', tiling', bound.trans (nG.trans hn)⟩

end Lax610153Proofs.MateTiling
