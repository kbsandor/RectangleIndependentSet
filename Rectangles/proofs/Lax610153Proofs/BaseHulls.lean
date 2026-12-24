import Lax610153.Children
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Groups
open Lax610153.Arms Lax610153.Panels Lax610153.Ports Lax610153.Transfer
open Lax610153.Schedules Lax610153.Subdivision

theorem finite_hull {S : Set ℝ} (h : S.Finite) : ∃ H, Hull S H := by
  rcases S.eq_empty_or_nonempty with empty | any
  · exact ⟨∅, empty.subset, Or.inl rfl⟩
  · obtain ⟨l, hl, low⟩ := S.exists_min_image id h any
    obtain ⟨r, hr, high⟩ := S.exists_max_image id h any
    exact ⟨Set.Icc l r, fun t ht => ⟨low t ht, high t ht⟩,
      Or.inr ⟨l, hl, r, hr, low r hr, rfl⟩⟩

theorem child_hulls {B : Cell} {A : Source B} {N : Layout B} (G : Lax610153.Children.Family A N) :
    ∃ H : Entry → Set ℝ,
      (∀ z ∈ entries G.U G.ports, Hull (G.bases z) (H z) ∧ (H z).Nonempty ∧
        H z ⊆ interior (port (G.host z.1) z.2) ∧
        reading N (G.host z.1, z.2) '' H z ⊆ Set.Ioo (G.slot z.1).1 (G.slot z.1).2) ∧
      ∀ z ∈ entries G.U G.ports, ∀ y ∈ entries G.U G.ports,
        physical (G.host z.1, z.2) = physical (G.host y.1, y.2) → z ≠ y →
        Disjoint (H z) (H y) := by
  classical
  let hosted (z : Entry) : Entry := (G.host z.1, z.2)
  have host_mem {z : Entry} (hz : z ∈ entries G.U G.ports) : hosted z ∈ entries N.U N.P :=
    ⟨G.parent z.1 hz.1, hz.2.1⟩
  have onBase {z : Entry} (hz : z ∈ entries G.U G.ports) {t : ℝ} (ht : t ∈ G.bases z) :
      t ∈ interior (port (G.host z.1) z.2) ∧
        reading N (hosted z) t ∈ Set.Ioo (G.slot z.1).1 (G.slot z.1).2 := by
    obtain ⟨w, ⟨hw, lab⟩, rfl⟩ := ht
    have hk := G.parent z.1 hz.1
    have slot := (G.ready z.1 hz.1).assigned hw
    obtain ⟨hE, hM, x, base, held⟩ := slot.1
    obtain ⟨i, hi, same, mid, _⟩ := N.til.bases w hE hM x base (G.host z.1) hk held
    have eq : i = z.2 := N.plan.spines.labels (N.til.portData _ hk i hi).1
      (N.til.portData _ hk z.2 hz.2.1).1 (same.trans lab.symm)
    refine ⟨eq ▸ mid, ?_⟩
    change (N.m (G.host z.1)).readPort z.2 w.tip.rod.bar.level ∈
      Set.Ioo (G.slot z.1).1 (G.slot z.1).2
    rw [(N.timed.schedule _ hk).reads w slot.1 z.2 hz.2.1 lab]
    exact slot.2
  have pick (z : Entry) (hz : z ∈ entries G.U G.ports) :
      ∃ I, Hull (G.bases z) I ∧ I.Nonempty ∧ I ⊆ interior (port (G.host z.1) z.2) ∧
        reading N (hosted z) '' I ⊆ Set.Ioo (G.slot z.1).1 (G.slot z.1).2 := by
    have finite : (G.bases z).Finite := by
      apply Set.Finite.image
      exact (drawn_info N.plan.done.1).1.subset
        (fun _ hw => ((G.ready z.1 hz.1).assigned hw.1).1.1)
    have any : (G.bases z).Nonempty := by
      obtain ⟨w, hw, lab⟩ := hz.2.2
      exact ⟨_, w, ⟨hw, lab⟩, rfl⟩
    obtain ⟨I, hull⟩ := finite_hull finite
    have present := any.mono hull.1
    rcases hull.2 with empty | ⟨l, hl, r, hr, _, eq⟩
    · exact (Set.not_nonempty_empty (empty ▸ present)).elim
    have hk := G.parent z.1 hz.1
    have portInterval : (interior (port (G.host z.1) z.2)).OrdConnected := by
      obtain ⟨a, b, _, portEq⟩ := (N.til.portData _ hk z.2 hz.2.1).2.1
      rw [portEq, interior_Icc]
      exact Set.ordConnected_Ioo
    let window := Set.Ioo (G.slot z.1).1 (G.slot z.1).2
    have readClock : Clock (reading N (hosted z)) :=
      (N.timed.schedule _ hk).clocks z.2 hz.2.1
    have timeInterval : (reading N (hosted z) ⁻¹' window).OrdConnected := by
      rcases readClock.mono with inc | dec
      · exact Set.ordConnected_Ioo.preimage_mono inc.monotone
      · exact Set.ordConnected_Ioo.preimage_anti dec.antitone
    refine ⟨I, hull, present, ?_, ?_⟩
    · rw [eq]
      exact portInterval.out (onBase hz hl).1 (onBase hz hr).1
    · rintro _ ⟨t, ht, rfl⟩
      exact timeInterval.out (onBase hz hl).2 (onBase hz hr).2 (eq ▸ ht)
  choose! H hH using pick
  refine ⟨H, hH, ?_⟩
  intro z hz y hy key ne
  by_cases same : hosted z = hosted y
  · have hostEq : G.host z.1 = G.host y.1 := congrArg Prod.fst same
    have rodEq : z.2 = y.2 := by
      change (hosted z).2 = (hosted y).2
      exact congrArg Prod.snd same
    have diff : z.1 ≠ y.1 := fun eq => ne (Prod.ext eq rodEq)
    have activeY : Lax610153.Children.active N (G.host y.1) (G.part y.1) z.2 := rodEq.symm ▸ hy.2
    have sep := G.runs z.1 hz.1 y.1 hy.1 diff hostEq z.2 hz.2 activeY
    apply Set.disjoint_left.mpr
    intro t htz hty
    have zTime := (hH z hz).2.2.2 (Set.mem_image_of_mem (reading N (hosted z)) htz)
    have yTime := (hH y hy).2.2.2 (Set.mem_image_of_mem (reading N (hosted y)) hty)
    rw [← same] at yTime
    rcases sep with first | second
    · exact (not_lt_of_ge (first.trans yTime.1.le)) zTime.2
    · exact (not_lt_of_ge (second.trans zTime.1.le)) yTime.2
  · exact (entries_apart N.til _ _ (host_mem hz) (host_mem hy) key same).mono
      (hH z hz).2.2.1 (hH y hy).2.2.1

end Lax610153Proofs
