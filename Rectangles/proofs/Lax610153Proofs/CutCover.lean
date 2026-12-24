import Lax610153Proofs.PanelTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions

theorem cut_components {D K : Set Rod} (s : Segment) (fin : K.Finite) (sub : K ⊆ D)
    (cover : ∀ p ∈ drawing D ∩ points s,
      p = along s s.lo ∨ p = along s s.hi ∨ p ∈ drawing K) :
    AtMostComponents (drawing D ∩ points s) (K.ncard + 2) := by
  classical
  let Z := drawing D ∩ points s
  let touching := fin.toFinset.filter (fun i => (points i.bar ∩ points s).Nonempty)
  let pick (i : Rod) : Point :=
    if h : (points i.bar ∩ points s).Nonempty then h.choose else along s s.lo
  let rodParts := touching.image (fun i => connectedComponentIn Z (pick i))
  let left := connectedComponentIn Z (along s s.lo)
  let right := connectedComponentIn Z (along s s.hi)
  have rodBound : rodParts.card ≤ K.ncard := by
    calc
      _ ≤ touching.card := Finset.card_image_le
      _ ≤ fin.toFinset.card := Finset.card_filter_le _ _
      _ = K.ncard := (Set.ncard_eq_toFinset_card K fin).symm
  refine ⟨insert left (insert right rodParts), ?_, ?_⟩
  · calc
      _ ≤ (insert right rodParts).card + 1 := Finset.card_insert_le _ _
      _ ≤ rodParts.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ K.ncard + 2 := by omega
  · intro p hp
    rcases cover p hp with rfl | rfl | hK
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.mp hK
    have meets : (points i.bar ∩ points s).Nonempty := ⟨p, hpi, hp.2⟩
    have picked : pick i ∈ points i.bar ∩ points s := by
      dsimp only [pick]
      rw [dif_pos meets]
      exact meets.choose_spec
    have inside : points i.bar ∩ points s ⊆ Z :=
      fun q hq => ⟨Set.mem_iUnion₂.mpr ⟨i, sub hi, hq.1⟩, hq.2⟩
    have same := connectedComponentIn_eq
      ((contact_connected i.bar s).subset_connectedComponentIn picked inside ⟨hpi, hp.2⟩)
    change connectedComponentIn Z p ∈ insert left (insert right rodParts)
    rw [← same]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr hi, meets⟩, rfl⟩))

end Lax610153Proofs
