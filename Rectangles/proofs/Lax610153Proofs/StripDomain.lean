import Lax610153.BandMaps
import Lax610153Proofs.BothWindows
import Lax610153Proofs.StripCount

namespace Lax610153Proofs
open Lax610153.BandMaps Lax610153.Bands Lax610153.TimeRanges
open Lax610153.Strips Lax610153.Paths Lax610153.Walks

/-- The outgoing domain is covered by all forward nonterminal rows and
the opposite copies of all noninitial rows. -/
theorem strip_domain {U : Set Strip} {D : Set Tick} {P : Lax610153.Walks.System}
    (p : Paired P) (til : Lax610153.Strips.Tiling D P U)
    (stays : ∀ x y, P x y → x ∈ D) (flip : ∀ x ∈ D, other x ∈ D) :
    domainCost P (2 * (locations U).ncard) := by
  let forward : Set (Strip × ℕ) := {q ∈ locations U | q.2 < q.1.len}
  let backward : Set (Strip × ℕ) := {q ∈ locations U | 0 < q.2}
  let direct (q : Strip × ℕ) := row q.1 q.2
  let reverse (q : Strip × ℕ) := other '' row q.1 q.2
  let F := direct '' forward ∪ reverse '' backward
  have subForward : forward ⊆ locations U := fun _ h => h.1
  have subBackward : backward ⊆ locations U := fun _ h => h.1
  have finiteForward := til.countable.subset subForward
  have finiteBackward := til.countable.subset subBackward
  refine ⟨F, (finiteForward.image direct).union (finiteBackward.image reverse), ?_, ?_, ?_⟩
  · have countForward := Set.ncard_le_ncard subForward til.countable
    have countBackward := Set.ncard_le_ncard subBackward til.countable
    calc
      F.ncard ≤ (direct '' forward).ncard + (reverse '' backward).ncard :=
        Set.ncard_union_le _ _
      _ ≤ forward.ncard + backward.ncard :=
        Nat.add_le_add (Set.ncard_image_le finiteForward) (Set.ncard_image_le finiteBackward)
      _ ≤ 2 * (locations U).ncard := by omega
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (til.valid q.1 hq.1.1).interval q.2 hq.1.2
    · exact flip_band ((til.valid q.1 hq.1.1).interval q.2 hq.1.2)
  · ext z
    constructor
    · intro hz
      obtain ⟨I, hI, mem⟩ := Set.mem_sUnion.mp hz
      rcases hI with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := mem
        have trace := (til.valid q.1 hq.1.1).trace x hx
        exact ⟨_, trace.1 q.2 hq.2⟩
      · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := mem
        have trace := (til.valid q.1 hq.1.1).trace x hx
        have next : q.2 - 1 + 1 = q.2 := by have := hq.2; omega
        have previous : q.2 - 1 < q.1.len := by have := hq.1.2; omega
        have edge := trace.1 (q.2 - 1) previous
        rw [next] at edge
        exact ⟨_, p.reverse _ _ edge⟩
    · rintro ⟨y, edge⟩
      obtain ⟨q, ⟨hq, mem | mem⟩, _⟩ := locate_unique til flip z (stays z y edge)
      · have nonterminal : q.2 < q.1.len := by
          by_contra! le
          obtain ⟨x, hx, eq⟩ := mem
          change q.1.route x q.2 = z at eq
          have last : q.2 = q.1.len := le_antisymm hq.2 le
          have trace := (til.valid q.1 hq.1).trace x hx
          exact trace.2.2 y (by rwa [← last, eq])
        exact Set.mem_sUnion.mpr ⟨direct q, Or.inl ⟨q, ⟨hq, nonterminal⟩, rfl⟩, mem⟩
      · have noninitial : 0 < q.2 := by
          by_contra! le
          obtain ⟨x, hx, eq⟩ := mem
          change q.1.route x q.2 = other z at eq
          have first : q.2 = 0 := Nat.eq_zero_of_le_zero le
          have trace := (til.valid q.1 hq.1).trace x hx
          exact trace.2.1 y (by rwa [← first, eq, other_other])
        exact Set.mem_sUnion.mpr
          ⟨reverse q, Or.inr ⟨q, ⟨hq, noninitial⟩, rfl⟩, other z, mem, other_other z⟩

end Lax610153Proofs
