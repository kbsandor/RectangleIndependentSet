import Lax610153Proofs.CostTransfer
import Lax610153Proofs.ComposeBands

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Subdivision
open Lax610153.Transfer Lax610153.Copies Lax610153.Refinement Lax610153.TimeRanges
open Lax610153.Walks Lax610153.Bands Lax610153.Schedules Lax610153.Intervals
open Lax610153.ItineraryWindows Lax610153.PositionTests

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ} {R V : Ranges}

/-- A band inside one position test uses a single transfer link on its
outgoing copy. At intact positions its mate also transports the other copy. -/
theorem intact_clock (_tr : Transfers G H J) (bnd : Bounded G H J L R V)
    {partition : Set Cell → Set (Set ℝ)} (tests : TestPartition G J R V partition)
    {C : Set Cell} (panel : C ∈ A.U) {I : Set Tick} (band : Band I)
    (onPanel : ∀ x ∈ I, x.1.1 = C) {W : Set ℝ} (window : W ∈ partition C)
    (within : ∀ x ∈ I, time x ∈ W)
    (intact : ∀ x ∈ I, together (change G J R V) x.1) :
    LocalMap I (mate (change G J R V)) ∧
      ∀ x ∈ I, change G J R V x (mate (change G J R V) x) ∧
        change G J R V (other x) (other (mate (change G J R V) x)) := by
  let F := change G J R V
  have paired (x : Tick) (hx : x ∈ I) : F x (mate F x) ∧ F (other x) (other (mate F x)) := by
    obtain ⟨v, l, r, pos, neg⟩ := intact x hx
    have distinct : l ≠ r := by
      intro eq
      subst r
      have clash := congrArg Prod.snd (bnd.transfer.2 (v, l) (x.1, true) (x.1, false) pos neg)
      contradiction
    obtain ⟨place, dir⟩ := x
    cases dir
    · rw [mate_match (P := F) bnd.transfer neg]
      change F (place, false) (v, r) ∧ F (place, true) (v, !r)
      exact ⟨neg, Bool.eq_not_of_ne distinct ▸ pos⟩
    · rw [mate_match (P := F) bnd.transfer pos]
      change F (place, true) (v, l) ∧ F (place, false) (v, !l)
      exact ⟨pos, Bool.eq_not_of_ne (Ne.symm distinct) ▸ neg⟩
  obtain ⟨x₀, hx₀⟩ := band.nonempty
  have atStart : ∃ y, F ((x₀.1.1, time x₀), x₀.2) y := ⟨_, (paired x₀ hx₀).1⟩
  obtain ⟨z, hz, src, copy, departure⟩ :=
    (on_departure (G := G) (J := J) (R' := R) (V := V) x₀.1.1 (time x₀) x₀.2).mp
      atStart
  have onLink : W ⊆ departs A J z :=
    (tests.link C panel W window z hz (src.trans (onPanel x₀ hx₀))).resolve_right
      (fun apart => Set.disjoint_left.mp apart (within x₀ hx₀) departure)
  let arrival (t : ℝ) := stamp V (z.2, G.clockAt z.2 t)
  have edge {t : ℝ} (ht : t ∈ J z) : F (readAt A R z.1 t) (arrival t) :=
    ⟨(z.1, priorReading A z.1 t), (z.2, G.clockAt z.2 t), ⟨hz, t, ht, rfl, rfl⟩, rfl, rfl⟩
  have readOnLink (x : Tick) (hx : x ∈ I) : ∃ t ∈ J z, readAt A R z.1 t = x := by
    obtain ⟨t, ht, input⟩ := onLink (within x hx)
    have fixed := band.fixed x₀ hx₀ x hx
    exact ⟨t, ht, Prod.ext (Prod.ext (src.trans fixed.1) input) (copy.trans fixed.2)⟩
  have sourceClock : Clock (priorReading A z.1) := motion_port (A.valid _ hz.2.2.2.1) _
  have arrivalClock : Clock (G.clockAt z.2) := motion_port (G.ready _ hz.1).valid _
  refine ⟨⟨?_, fun t => G.clockAt z.2 (Function.invFun (priorReading A z.1) t),
    clock_comp (clock_inv sourceClock) arrivalClock, ?_⟩, paired⟩
  · intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := readOnLink x hx
    obtain ⟨u, hu, rfl⟩ := readOnLink y hy
    rw [mate_match (P := F) bnd.transfer (edge ht), mate_match (P := F) bnd.transfer (edge hu)]
    exact ⟨rfl, rfl⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := readOnLink x hx
    rw [mate_match (P := F) bnd.transfer (edge ht)]
    change G.clockAt z.2 t =
      G.clockAt z.2 (Function.invFun (priorReading A z.1) (priorReading A z.1 t))
    rw [Function.leftInverse_invFun sourceClock.bij.1 t]

end Lax610153Proofs
