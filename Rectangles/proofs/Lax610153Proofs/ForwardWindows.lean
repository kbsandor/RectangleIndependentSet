import Lax610153Proofs.ReflectStop
import Lax610153Proofs.WindowSplit

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies
open scoped Classical
variable {P Q E : Lax610153.Walks.System} {n k i j : ℕ} {a b : ℕ → Tick} {x y : Tick}
open Lax610153.Bands
variable {D I J : Set Tick} {F G : Set (Set Tick)} {f g : Tick → Tick}
open Lax610153.Strips Lax610153.ItineraryWindows Lax610153.Schedules Lax610153.Predecessor
open Lax610153.Versions (Record)
variable {B : Cell} {A : Source B} {m s : ℕ}

theorem forward_windows (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (h : Charts D P F) (k : ℕ) :
    ∃ G, Split D G ∧ G.ncard ≤ (k+1) * F.ncard ∧ Windows P F k G := by
  have step (J) (hj : J ∈ F) := turn_clock r sub h hj
  induction k with
  | zero =>
    refine ⟨F,h.toSplit,by simp,?_,?_⟩
    · intro I hi i le
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact ⟨I,hi,fun _ hx => hx⟩
    · intro I hi i le
      obtain rfl := Nat.eq_zero_of_le_zero le
      exact ⟨(h.band _ hi).fixed,_,id_clock,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨G,q,cost,old⟩ := ih
    obtain ⟨H,t,bound,parts⟩ :=
      window_split h.toSplit q (turn_bijective p) (turn_stays p h) step
    refine ⟨H,t,bound.trans ?_,?_,?_⟩
    · rw [Nat.succ_mul (k+1)]
      omega
    · intro I hi i le
      obtain ⟨J,hj,K,hk,ij,fik⟩ := parts I hi
      cases i with
      | zero => exact ⟨J,hj,fun _ hx => ij hx⟩
      | succ i =>
        obtain ⟨L,hl,l⟩ := old.tests K hk i (Nat.le_of_succ_le_succ le)
        exact ⟨L,hl,fun x hx => by rw [route_first]; exact l _ (fik hx)⟩
    · intro I hi i le
      obtain ⟨J,hj,K,hk,ij,fik⟩ := parts I hi
      cases i with
      | zero => exact ⟨(t.band _ hi).fixed,_,id_clock,fun _ _ => rfl⟩
      | succ i =>
        have g := old.maps K hk i (Nat.le_of_succ_le_succ le)
        obtain ⟨a,u,eq⟩ := (step J hj).read
        obtain ⟨b,v,eq'⟩ := g.read
        constructor
        · intro x hx y hy
          rw [route_first,route_first]
          exact g.fixed _ (fik hx) _ (fik hy)
        · refine ⟨_,clock_comp u v,fun x hx => ?_⟩
          rw [route_first,eq' _ (fik hx),eq _ (ij hx)]

theorem window_stop (h : Charts D P F) (w : Windows P F k G) (hi : I ∈ G)
    (hx : x ∈ I) (hy : y ∈ I) (le : i ≤ k) :
    stop P (route P x i) ↔ stop P (route P y i) := by
  obtain ⟨J,hj,test⟩ := w.tests I hi _ le
  exact h.status J hj _ (test x hx) _ (test y hy)

theorem window_complete (h : Charts D P F) (w : Windows P F k G) (hi : I ∈ G)
    (hx : x ∈ I) (hy : y ∈ I) (le : n ≤ k) (cx : complete P n (route P x)) :
    complete P n (route P y) := by
  obtain ⟨J,hj,test⟩ := w.tests I hi 0 (Nat.zero_le k)
  refine ⟨?_,(h.start J hj _ (test x hx) _ (test y hy)).mp cx.2.1,
    (window_stop h w hi hx hy le).mp cx.2.2⟩
  intro i lt
  have running : ¬stop P (route P y i) := fun sy =>
    (window_stop h w hi hx hy (lt.le.trans le)).mpr sy _ (cx.1 i lt)
  rw [route_succ,turn,other_other]
  exact mate_go running

theorem window_row (q : Split D G) (w : Windows P F k G) (hi : I ∈ G)
    (le : i ≤ k) : Band ((fun x => route P x i) '' I) := by
  obtain ⟨fixed,c,ck,read⟩ := w.maps _ hi i le
  exact band_image (q.band _ hi) fixed ck read

end Lax610153Proofs
