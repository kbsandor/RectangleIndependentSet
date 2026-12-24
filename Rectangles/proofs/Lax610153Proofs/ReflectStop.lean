import Lax610153.ItineraryWindows
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.ReturnClock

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

theorem mate_edge (p : Paired P) (h : P x y) : mate P x = y := by
  have e : ∃ z, P x z := ⟨y,h⟩
  rw [mate,dif_pos e]
  exact p.matching.1 x _ y e.choose_spec h

theorem mate_stop (h : stop P x) : mate P x = x :=
  dif_neg (by rintro ⟨y,e⟩; exact h y e)

theorem mate_go (h : ¬stop P x) : P x (mate P x) := by
  have e : ∃ z, P x z := by
    by_contra no
    exact h fun y edge => no ⟨y,edge⟩
  rw [mate,dif_pos e]
  exact e.choose_spec

theorem mate_square (p : Paired P) : Function.Involutive (mate P) := by
  intro x
  by_cases st : stop P x
  · rw [mate_stop st,mate_stop st]
  exact mate_edge p (p.reverse _ _ (mate_go st))

theorem turn_bijective (p : Paired P) : Function.Bijective (turn P) :=
  (show Function.Involutive other from other_other).bijective.comp (mate_square p).bijective

theorem turn_stays (p : Paired P) (h : Charts D P F) : turn P '' D = D := by
  have stable (x : Tick) (hx : x ∈ D) : mate P x ∈ D := by
    by_cases st : stop P x
    · rwa [mate_stop st]
    exact h.stays _ _ (p.reverse _ _ (mate_go st))
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact h.flip _ (stable _ hy)
  · intro hx
    refine ⟨mate P (other x),stable _ (h.flip _ hx),?_⟩
    rw [turn,mate_square p,other_other]

theorem route_zero (P : Lax610153.Walks.System) (x : Tick) : route P x 0 = x := rfl

theorem route_succ (P : Lax610153.Walks.System) (x : Tick) (i : ℕ) :
    route P x (i+1) = turn P (route P x i) := Function.iterate_succ_apply' _ _ _

theorem route_first (P : Lax610153.Walks.System) (x : Tick) (i : ℕ) :
    route P x (i+1) = route P (turn P x) i := Function.iterate_succ_apply _ _ _

theorem route_at (p : Paired P) (go : follows P n a) : ∀ i ≤ n, route P (a 0) i = a i := by
  intro i
  induction i with
  | zero => exact fun _ => rfl
  | succ i ih =>
    intro hi
    rw [route_succ,ih (Nat.le_of_succ_le hi),turn,mate_edge p (go _ hi),other_other]

theorem turn_clock (r : Record A m s) (sub : ∀ x y, P x y → r.P x y)
    (h : Charts D P F) (hi : I ∈ F) : LocalMap I (turn P) := by
  have band := h.band _ hi
  obtain ⟨z,hz⟩ := band.nonempty
  by_cases st : stop P z
  · have eq (x) (hx : x ∈ I) : turn P x = other x := by
      rw [turn,mate_stop ((h.status I hi _ hz x hx).mp st)]
    constructor
    · intro x hx y hy
      rw [eq x hx,eq y hy]
      have same := band.fixed x hx y hy
      exact ⟨same.1,congrArg Bool.not same.2⟩
    · exact ⟨_,id_clock,fun x hx => by rw [eq x hx]; rfl⟩
  have go (x) (hx : x ∈ I) : P x (mate P x) :=
    mate_go (fun s => st ((h.status I hi _ hz x hx).mpr s))
  constructor
  · intro x hx y hy
    have same := h.arrive I hi _ hx _ hy _ _ (go x hx) (go y hy)
    exact ⟨same.1,congrArg Bool.not same.2⟩
  obtain ⟨c,ck,read⟩ := step_clock r (sub _ _ (go z hz))
  exact ⟨c,ck,fun x hx => (read _ _ (sub _ _ (go x hx)) (band.fixed _ hz x hx)
    (h.arrive _ hi _ hz _ hx _ _ (go z hz) (go x hx))).symm⟩

end Lax610153Proofs
