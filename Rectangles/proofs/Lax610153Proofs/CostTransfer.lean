import Lax610153.BandMaps
import Lax610153Proofs.ArrivalDisjoint
import Lax610153Proofs.ClockLaws
import Lax610153Proofs.CommonPreimages

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Subdivision Lax610153.Children
open Lax610153.Transfer Lax610153.Copies Lax610153.Refinement Lax610153.TimeRanges
open Lax610153.Walks Lax610153.Bands Lax610153.BandMaps Lax610153.Schedules
open Lax610153.Intervals Lax610153.ItineraryWindows Lax610153.PositionTests Lax610153.Orientation

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ} {R' V : Ranges}

private theorem mate_of_matching {P : Lax610153.Walks.System} (m : PartialMatching P)
    {a b : Tick} (ab : P a b) : mate P a = b := by
  have domain : ∃ x, P a x := ⟨b, ab⟩
  rw [mate, dif_pos domain]
  exact m.1 _ _ _ domain.choose_spec ab

/-- Each active link contributes one departure band. On it the transfer reads
the old clock in reverse and then applies the new clock. -/
theorem cost_transfer (tr : Transfers G H J) (bnd : Bounded G H J L R' V) :
    Cost (change G J R' V) (links G).ncard := by
  classical
  let arrival (z : Entry × Entry) (t : ℝ) : Tick := stamp V (z.2, G.clockAt z.2 t)
  let piece (z : Entry × Entry) : Set Tick := readAt A R' z.1 '' J z
  let F := piece '' links G
  have edge {z : Entry × Entry} (hz : z ∈ links G) {t : ℝ} (ht : t ∈ J z) :
      change G J R' V (readAt A R' z.1 t) (arrival z t) :=
    ⟨(z.1, priorReading A z.1 t), (z.2, G.clockAt z.2 t), ⟨hz, t, ht, rfl, rfl⟩, rfl, rfl⟩
  have clocks {z : Entry × Entry} (hz : z ∈ links G) :
      Clock (priorReading A z.1) ∧ Clock (G.clockAt z.2) :=
    ⟨motion_port (A.valid _ hz.2.2.2.1) _, motion_port (G.ready _ hz.1).valid _⟩
  have band {z : Entry × Entry} (hz : z ∈ links G) : Band (piece z) := by
    have ord : (departs A J z).OrdConnected := by
      obtain ⟨l, r, _, eq⟩ := (time_intervals tr hz).1
      rw [eq]
      exact Set.ordConnected_Icc
    refine ⟨(tr.intervals z hz).2.1.image _, ?_, ?_⟩
    · rintro _ ⟨t, _, rfl⟩ _ ⟨u, _, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ q same lower upper
      have hit : time q ∈ departs A J z :=
        ord.out (Set.mem_image_of_mem _ ht) (Set.mem_image_of_mem _ hu)
          ⟨lower, upper⟩
      obtain ⟨x, hx, eq⟩ := hit
      exact ⟨x, hx, Prod.ext (Prod.ext same.1 eq) same.2⟩
  refine ⟨bnd.transfer, F, ⟨⟨tr.finite.image _, ?_, ?_⟩, ?_⟩, Set.ncard_image_le tr.finite, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact band hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩ diff
    apply Set.disjoint_left.mpr
    rintro x ⟨t, ht, eq⟩ ⟨u, hu, eq'⟩
    have f : change G J R' V x (arrival z t) := eq ▸ edge hz ht
    have g : change G J R' V x (arrival y u) := eq' ▸ edge hy hu
    have same := bnd.transfer.1 x _ _ f g
    have dst : z.2.1 = y.2.1 := congrArg (fun q : Tick => q.1.1) same
    have index : V.index z.2 = V.index y.2 := congrArg Prod.snd same
    have tick : G.clockAt z.2 t = G.clockAt y.2 u := congrArg (fun q : Tick => q.1.2) same
    exact Set.disjoint_left.mp
      (arrival_disjoint bnd z y hz hy dst index (fun e => diff (congrArg piece e)))
      (Set.mem_image_of_mem _ ht) ⟨u, hu, tick.symm⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨_, ⟨z, hz, rfl⟩, t, ht, rfl⟩ := Set.mem_sUnion.mp hx
      exact ⟨_, edge hz ht⟩
    · intro hx
      obtain ⟨z, hz, panel, copy, t, ht, eq⟩ :=
        (on_departure (G := G) (J := J) (R' := R') (V := V) x.1.1 x.1.2 x.2).mp hx
      exact Set.mem_sUnion.mpr ⟨piece z, ⟨z, hz, rfl⟩, t, ht, Prod.ext (Prod.ext panel eq) copy⟩
  · rintro _ ⟨z, hz, rfl⟩
    have clock := clocks hz
    let read (t : ℝ) := G.clockAt z.2 (Function.invFun (priorReading A z.1) t)
    refine ⟨⟨?_, read, clock_comp (clock_inv clock.1) clock.2, ?_⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
      rw [mate_of_matching (P := change G J R' V) bnd.transfer (edge hz ht), mate_of_matching (P := change G J R' V) bnd.transfer (edge hz hu)]
      exact ⟨rfl, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [mate_of_matching (P := change G J R' V) bnd.transfer (edge hz ht)]
      change G.clockAt z.2 t = G.clockAt z.2 (Function.invFun (priorReading A z.1) (priorReading A z.1 t))
      rw [Function.leftInverse_invFun clock.1.bij.1 t]
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, edge hz ht⟩

end Lax610153Proofs
