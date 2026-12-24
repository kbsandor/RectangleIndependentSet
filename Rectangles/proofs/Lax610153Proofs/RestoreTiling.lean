import Lax610153.StripFamily
import Lax610153Proofs.TileAway

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Bands Lax610153.Predecessor Lax610153.Strips
open Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Versions (Record)

/-- Both copies of every cycle row, including positions with no protected
edge, form a finite cover of the positions occupied by the cycles. -/
theorem ring_bands {B : Cell} {A : Source B} {m s k : ℕ} {r : Record A m s}
    {R : Set (Cycle s)} (rings : Rings r R) (cap : ∀ C ∈ R, C.len ≤ k) :
    ∃ F : Set (Set Tick), F.Finite ∧ F.ncard ≤ 2 * (R.ncard * k) ∧
      (∀ I ∈ F, Band I ∧ I ⊆ states r) ∧ ⋃₀ F = {x | onRing R x} := by
  let indices := {p : Cycle s × ℕ | p.1 ∈ R ∧ p.2 < p.1.len}
  let box := R ×ˢ (Finset.range k : Set ℕ)
  have included : indices ⊆ box :=
    fun p hp => ⟨hp.1, Finset.mem_range.mpr (hp.2.trans_le (cap p.1 hp.1))⟩
  have boxFinite : box.Finite := rings.finite.prod (Finset.range k).finite_toSet
  have count : indices.ncard ≤ R.ncard * k := by
    calc
      indices.ncard ≤ box.ncard := Set.ncard_le_ncard included boxFinite
      _ = R.ncard * k := by
        change (R ×ˢ (Finset.range k : Set ℕ)).ncard = _
        rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
  let row (p : Cycle s × ℕ) := p.1.row p.2 '' p.1.base
  let forward := row '' indices
  let backward := (fun I : Set Tick => other '' I) '' forward
  have forwardFinite : forward.Finite := (boxFinite.subset included).image _
  have backwardFinite : backward.Finite := forwardFinite.image _
  have costF : forward.ncard ≤ R.ncard * k :=
    (Set.ncard_image_le (boxFinite.subset included)).trans count
  have costB : backward.ncard ≤ R.ncard * k :=
    (Set.ncard_image_le forwardFinite).trans costF
  have forwardBands : ∀ I ∈ forward, Band I ∧ I ⊆ states r := by
    rintro _ ⟨⟨C, i⟩, hi, rfl⟩
    have reg := rings.regular C hi.1
    have map := reg.maps i hi.2
    obtain ⟨clock, law, read⟩ := map.read
    refine ⟨band_image reg.band map.fixed law read, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact rings.inside C hi.1 i hi.2 x hx
  refine ⟨forward ∪ backward, forwardFinite.union backwardFinite, ?_, ?_, ?_⟩
  · have le := (Set.ncard_union_le forward backward).trans (Nat.add_le_add costF costB)
    simpa only [two_mul] using le
  · rintro I (hI | ⟨J, hJ, rfl⟩)
    · exact forwardBands I hI
    · obtain ⟨band, inside⟩ := forwardBands J hJ
      refine ⟨flip_band band, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(inside hx).1, (inside hx).2⟩
  · ext x
    constructor
    · rintro ⟨I, (hI | ⟨J, hJ, rfl⟩), hx⟩
      · obtain ⟨⟨C, i⟩, hi, rfl⟩ := hI
        obtain ⟨u, hu, rfl⟩ := hx
        exact ⟨C, hi.1, u, hu, i, hi.2, rfl⟩
      · obtain ⟨⟨C, i⟩, hi, rfl⟩ := hJ
        obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
        exact ⟨C, hi.1, u, hu, i, hi.2, rfl⟩
    · rintro ⟨C, hC, u, hu, i, hi, eq⟩
      have inForward : row (C, i) ∈ forward := ⟨(C, i), ⟨hC, hi⟩, rfl⟩
      have inRow : C.row i u ∈ row (C, i) := ⟨u, hu, rfl⟩
      by_cases same : (C.row i u).2 = x.2
      · exact Set.mem_sUnion_of_mem (Prod.ext eq same ▸ inRow) (Or.inl inForward)
      · have flipped : other (C.row i u) = x := by
          apply Prod.ext (x := other (C.row i u)) eq
          change (!(C.row i u).2) = x.2
          revert same
          cases (C.row i u).2 <;> cases x.2 <;> decide
        have on : x ∈ other '' row (C, i) := ⟨C.row i u, inRow, flipped⟩
        exact Set.mem_sUnion_of_mem on (Or.inr ⟨row (C, i), inForward, rfl⟩)

/-- Tile all path positions outside the cycles, including the positions
where the path has length zero. -/
theorem restore_tiling {B : Cell} {A : Source B} {m s k z : ℕ} {M : Layer s}
    (r : Record A m s) (ready : Ready r M z) (cap : ∀ C ∈ M.rings, C.len ≤ k)
    (small : short M.path k) :
    ∃ V, Tiling {x ∈ states r | ¬ onRing M.rings x} M.path V ∧
      (∀ u ∈ V, u.len ≤ k) ∧
      (locations V).ncard ≤
        (k+1)^2 * (24 * (z + 2 * (z * k) + 2 * r.D.ncard) + 12 * A.U.ncard) := by
  obtain ⟨F, finite, count, bands, cover⟩ := ring_bands ready.cycles cap
  have size : F.ncard ≤ 2 * (z * k) :=
    count.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right k ready.count))
  have flip : ∀ x, x ∈ ⋃₀ F ↔ other x ∈ ⋃₀ F := by
    intro x
    rw [cover]
    rfl
  have away : ∀ x y, M.path x y → x ∉ ⋃₀ F := by
    rw [cover]
    exact ready.away
  obtain ⟨V, tiling, lengths, bound⟩ :=
    tile_away r ready.paired ready.sub ready.cost finite bands flip away small
  rw [cover] at tiling
  refine ⟨V, tiling, lengths, bound.trans (Nat.mul_le_mul_left _ ?_)⟩
  omega

end Lax610153Proofs
