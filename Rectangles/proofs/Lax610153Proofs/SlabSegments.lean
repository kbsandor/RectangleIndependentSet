import Lax610153Proofs.SlabCosts
import Lax610153Proofs.FreeBands

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripPrefixes Lax610153.Spines
open Lax610153.BandRegions Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Versions (Record base)
open scoped Classical

/-- A nonempty connected set covered by pairwise disjoint tile interiors
lies in exactly one of them. -/
theorem connected_tile {V : Finset Region} {K : Region} (conn : IsPreconnected K)
    (ne : K.Nonempty) (apart : (V : Set Region).PairwiseDisjoint interior)
    (full : ∀ p ∈ K, ∃ T ∈ V, p ∈ interior T) :
    ∃! T, T ∈ V ∧ K ⊆ interior T := by
  obtain ⟨p, hp⟩ := ne
  obtain ⟨T, hT, inT⟩ := full p hp
  let others : Region := ⋃ Q ∈ V.erase T, interior Q
  have openOthers : IsOpen others := isOpen_biUnion fun _ _ => isOpen_interior
  have separate : Disjoint (interior T) others := by
    apply Set.disjoint_left.mpr
    intro q qT qo
    obtain ⟨Q, hQ, qQ⟩ := Set.mem_iUnion₂.mp qo
    obtain ⟨different, mem⟩ := Finset.mem_erase.mp hQ
    exact Set.disjoint_left.mp (apart hT mem different.symm) qT qQ
  have cover : K ⊆ interior T ∪ others := by
    intro q hq
    obtain ⟨Q, hQ, qQ⟩ := full q hq
    by_cases same : Q = T
    · exact Or.inl (same ▸ qQ)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨Q, Finset.mem_erase.mpr ⟨same, hQ⟩, qQ⟩)
  obtain inside | outside := conn.subset_or_subset isOpen_interior openOthers separate cover
  · refine ⟨T, ⟨hT, inside⟩, ?_⟩
    rintro Q ⟨hQ, allQ⟩
    by_contra different
    exact Set.disjoint_left.mp (apart hQ hT different) (allQ hp) inT
  · exact (Set.disjoint_left.mp separate inT (outside hp)).elim

/-- Every binary split charges the parent and both children. Every leaf,
including a peeled remainder, has its own boundary bound. -/
inductive SlabPeeling.Bounded (U : Finset Region) (k : ℕ) :
    {P : Region} → {V : Finset Region} → SlabPeeling U P V → Prop
  | leaf {P : Region} {host : IsRegion P} (price : sides P ≤ 128*k^2) :
      Bounded U k (SlabPeeling.leaf P host)
  | split {P R : Region} {V : Finset Region} {cut : R ∈ U}
      {host : IsRegion P} {part : IsRegion R} {sub : R ⊆ P} {next : SlabPeeling U R V}
      (price : sides P + sides R + sides (closure (P \ R)) ≤ 192*k^2)
      (leafPrice : sides (closure (P \ R)) ≤ 128*k^2)
      (rest : Bounded U k next) : Bounded U k (SlabPeeling.split cut host part sub next)

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}

/-- A uniform sweep-interval budget for the host and each cut bounds
every node of the actual peeling tree. -/
theorem slab_peeling_width (r : Record A m s) {U V : Finset Region} {P : Region}
    {k : ℕ} (tree : SlabPeeling U P V)
    (root : ∃ f : Tick → Prop, (∀ x, f x → x ∈ states r) ∧ intervals f k ∧ P = sweep A f)
    (cuts : ∀ R ∈ U,
      ∃ f : Tick → Prop, (∀ x, f x → x ∈ states r) ∧ intervals f k ∧ R = sweep A f) :
    SlabPeeling.Bounded U k tree := by
  induction tree with
  | leaf P host =>
    obtain ⟨f, valid, size, eq⟩ := root
    have bound := (sweep_complexity r valid size).2
    have price : sides P ≤ 128*k^2 := by
      rw [eq]
      exact bound.trans (Nat.mul_le_mul_right _ (show 32 ≤ 128 by decide))
    exact SlabPeeling.Bounded.leaf (host := host) price
  | @split P R V cut host part sub next ih =>
    have boundedRest := ih (cuts R cut)
    obtain ⟨g, validG, sizeG, eqG⟩ := root
    obtain ⟨f, validF, sizeF, eqF⟩ := cuts R cut
    have priceP : sides P ≤ 32*k^2 := eqG ▸ (sweep_complexity r validG sizeG).2
    have priceR : sides R ≤ 32*k^2 := eqF ▸ (sweep_complexity r validF sizeF).2
    have leafPrice : sides (closure (P \ R)) ≤ 128*k^2 := by
      rw [eqG, eqF]
      exact (slab_complexity r validF validG sizeF sizeG).2
    have price : sides P + sides R + sides (closure (P \ R)) ≤ 192*k^2 := by
      calc
        _ ≤ 32*k^2 + 32*k^2 + 128*k^2 := Nat.add_le_add (Nat.add_le_add priceP priceR) leafPrice
        _ = 192*k^2 := by ring
    exact SlabPeeling.Bounded.split (cut := cut) (host := host) (part := part) (sub := sub)
      price leafPrice boundedRest

variable {X : Sheet m s} {v : Fin m} {i : Index s}

/-- A segment that survives the strict-cut tests belongs wholly to one
open slab, and all nodes of the chosen binary dissection have bounded
boundary complexity. -/
theorem whole_slab_segments (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v)
    (U : Finset ℝ) :
    let cuts := U.image (portion A i)
    let k := (s+1)*(base s)^m
    ∃ (V : Finset Region) (tree : SlabPeeling cuts (zone A i) V),
      SlabPeeling.Bounded cuts k tree ∧ V.card ≤ U.card+1 ∧
      (⋃ T ∈ V, T) = zone A i ∧ (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, IsRegion T ∧ sides T ≤ 128*k^2) ∧
      (∀ e : Segment, followsCuts A (fun _ => U) i e →
        ∃! T, T ∈ V ∧ points e ⊆ interior T) := by
  dsimp only
  let k := (s+1)*(base s)^m
  obtain ⟨V, tree, count, cover, apart, _, shape, pointSlab⟩ := whole_slab_partition hs h hi U
  have rowBound : rows i ≤ k :=
    (strip_intervals hs h hi).1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hostIntervals : intervals (whole i) k := by
    obtain ⟨W, fin, size, band, eq⟩ := whole_intervals h hi
    exact ⟨W, fin, size.trans rowBound, band, eq⟩
  have width := slab_peeling_width r tree
    ⟨whole i, whole_state h hi, hostIntervals, rfl⟩ (by
      intro R hR
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
      exact ⟨readAt i t, prefix_state h hi t, (strip_intervals hs h hi).2 t, rfl⟩)
  refine ⟨V, tree, width, count, cover, apart, shape, ?_⟩
  intro e safe
  apply connected_tile (segment_connected e) (segment_nonempty e) apart
  intro p hp
  have all (t : ℝ) (ht : t ∈ U) : p ∈ interior (portion A i t) ∨ p ∉ portion A i t := by
    rcases safe.2 t ht with inner | disjoint
    · exact Or.inl (inner hp)
    · exact Or.inr (Set.disjoint_left.mp disjoint hp)
  obtain ⟨T, inside, _⟩ := pointSlab p (safe.1 hp) all
  exact ⟨T, inside.1, inside.2⟩

end Lax610153Proofs
