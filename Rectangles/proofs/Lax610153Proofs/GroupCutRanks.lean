import Lax610153Proofs.GroupCutGuards
import Lax610153Proofs.GroupCutCover
import Lax610153Proofs.GenericPanel
import Lax610153Proofs.WholeRows
import Mathlib.Topology.Maps.Proper.Basic

/-! Extending ranks at seams by limits of generic prefix events. -/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.SweepCharges Lax610153.SegmentTrees
open Lax610153.Groups Lax610153.Predecessor Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Strips Lax610153.CyclicStrip Lax610153.PrefixOrder
open Lax610153.StripPrefixes Lax610153.TimeRanges Lax610153.BandRegions Lax610153.Bands
open Lax610153.Slices
open Lax610153.Versions (Record base)
open scoped Classical

/-- The frontier events of a rank-indexed family of prefixes. -/
def prefixEvents {α : Type} (prefixAt : α → Region) : Set (Point × α) :=
  {q | q.1 ∈ frontier (prefixAt q.2)}

/-- A compact range of ranks allows each interior mark to inherit a
limiting rank from generic points. This includes marks on seams. -/
theorem group_mark_rank {α : Type} [TopologicalSpace α] [CompactSpace α] [Nonempty α]
    {P : Region} {Z : Set ℝ} (count : Z.Countable) (prefixAt : α → Region)
    (event : ∀ p ∈ interior P, p.1 ∉ Z → p.2 ∉ Z → ∃ r, (p, r) ∈ prefixEvents prefixAt) :
    ∃ rank : Point → α, ∀ p ∈ interior P, (p, rank p) ∈ closure (prefixEvents prefixAt) := by
  let D := Prod.fst '' closure (prefixEvents prefixAt)
  have closed : IsClosed D := isClosedMap_fst_of_compactSpace _ isClosed_closure
  have rankAt (p : Point) (hp : p ∈ interior P) :
      ∃ r, (p, r) ∈ closure (prefixEvents prefixAt) := by
    have inD : p ∈ D := by
      by_contra out
      obtain ⟨q, hq, hx, hy⟩ := generic_open_point (isOpen_interior.sdiff closed)
        ⟨p, hp, out⟩ count
      obtain ⟨r, hr⟩ := event q hq.1 hx hy
      exact hq.2 ⟨(q, r), subset_closure hr, rfl⟩
    obtain ⟨⟨q, r⟩, hit, rfl⟩ := inD
    exact ⟨r, hit⟩
  choose! rank read using rankAt
  exact ⟨rank, read⟩

/-- A limiting mark rank is weakly ordered by the prefix containing
the mark, even before any guard has been added. -/
theorem group_mark_rank_bounds {α : Type} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {prefixAt : α → Region} (nested : Monotone prefixAt)
    (closed : ∀ r, IsClosed (prefixAt r)) {p : Point} {r s : α}
    (hit : (p, r) ∈ closure (prefixEvents prefixAt)) :
    (p ∈ interior (prefixAt s) → r ≤ s) ∧ (p ∉ prefixAt s → s ≤ r) := by
  constructor
  · intro inside
    by_contra! later
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, hEvent⟩ :=
      mem_closure_iff.mp hit _ (isOpen_interior.prod isOpen_Ioi) ⟨inside, later⟩
    exact hEvent.2 (interior_mono (nested hu.le) hq)
  · intro out
    by_contra! earlier
    obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, hEvent⟩ :=
      mem_closure_iff.mp hit _ ((closed s).isOpen_compl.prod isOpen_Iio) ⟨out, earlier⟩
    exact hq (nested hu.le ((closed u).frontier_subset hEvent))

/-- The guarded dissection follows from generic frontier events and
guards covering their closed limit at each fixed rank. Strict rank
separation is derived from the prefix order. -/
theorem cuts_within_group_of_events {α ι : Type} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [CompactSpace α] [Nonempty α]
    {S : ι → Segment} {V : Finset ι} {k d G : ℕ} {P : Region} {Z : Set ℝ}
    (prefixAt guard : α → Region) (M : Finset Point)
    (host : IsRegion P) (hostSides : sides P ≤ k) (hk : 1 ≤ k) (hG : 1 ≤ G)
    (inside : ∀ p ∈ M, p ∈ interior P)
    (data : ∀ r, IsRegion (prefixAt r) ∧ prefixAt r ⊆ P ∧ sides (prefixAt r) ≤ k ∧
      IsRegion (guard r) ∧ sides (guard r) ≤ k)
    (nested : Monotone prefixAt) (count : Z.Countable)
    (event : ∀ p ∈ interior P, p.1 ∉ Z → p.2 ∉ Z → ∃ r, (p, r) ∈ prefixEvents prefixAt)
    (limits : ∀ p ∈ interior P, ∀ r, (p, r) ∈ closure (prefixEvents prefixAt) → p ∈ guard r)
    (loss : ∀ r, ∃ E : Finset ι, E.card ≤ k*d ∧
      ∀ i ∈ V, i ∉ E → respects (S i) (prefixAt r) ∧ Disjoint (points (S i)) (guard r)) :
    ∃ (U : Finset α) (W : Finset Region) (E : Finset ι) (Y : Set Region),
      G*U.card ≤ M.card ∧ E.card ≤ k*d*U.card ∧ W.card ≤ U.card+1 ∧
      (W : Set Region) ⊆ Y ∧
      (∀ T ∈ W, IsRegion T ∧ sides T ≤ 2*(16*k^2)^2 ∧
        (M.filter (· ∈ interior T)).card < G) ∧
      RegionTree (192*k^2 + 8*k^2 + 4*(16*k^2)^2) P Y ∧
      (∀ i ∈ V, i ∉ E → points (S i) ⊆ interior P →
        ∃ T ∈ W, points (S i) ⊆ interior T) := by
  obtain ⟨rank, atRank⟩ := group_mark_rank count prefixAt event
  have closed (r : α) := region_isClosed (data r).1
  have different (p : Point) (hp : p ∈ M) (r : α) (away : p ∉ guard r) :
      rank p ≠ r := by
    intro same
    exact away (limits p (inside p hp) r (same ▸ atRank p (inside p hp)))
  refine cuts_within_group rank prefixAt guard M host hostSides hk hG data nested ?_ ?_ loss
  · intro p hp r away enters
    exact lt_of_le_of_ne ((group_mark_rank_bounds nested closed (atRank p (inside p hp))).1 enters)
      (different p hp r away)
  · intro p hp r away exits
    exact lt_of_le_of_ne ((group_mark_rank_bounds nested closed (atRank p (inside p hp))).2 exits)
      (different p hp r away).symm

/-- Thickening the charged closed level segments supplies all the
guards, while preserving the same per-cut set of segment losses. -/
theorem group_rank_guards_from_levels {α ι : Type} [TopologicalSpace α]
    {S : ι → Segment} {V : Finset ι} {P : Region} {n k d : ℕ}
    (prefixAt : α → Region) (levels : α → Finset Segment)
    (size : ∀ r, (levels r).card ≤ n)
    (limits : ∀ p ∈ interior P, ∀ r, (p, r) ∈ closure (prefixEvents prefixAt) →
      ∃ s ∈ levels r, p ∈ points s)
    (charge : ∀ r, ∃ E : Finset ι, E.card ≤ k*d ∧
      ∀ i ∈ V, i ∉ E → respects (S i) (prefixAt r) ∧
        ∀ s ∈ levels r, Disjoint (points (S i)) (points s)) :
    ∃ guard : α → Region,
      (∀ r, IsRegion (guard r) ∧ sides (guard r) ≤ 8*n^2) ∧
      (∀ p ∈ interior P, ∀ r, (p, r) ∈ closure (prefixEvents prefixAt) → p ∈ guard r) ∧
      (∀ r, ∃ E : Finset ι, E.card ≤ k*d ∧
        ∀ i ∈ V, i ∉ E → respects (S i) (prefixAt r) ∧ Disjoint (points (S i)) (guard r)) := by
  choose E cost safe using charge
  have available (r : α) := group_guard_of_levels S (V \ E r) (levels r)
    (fun i hi => (safe r i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).2)
  choose guard geom using available
  refine ⟨guard, fun r => ⟨(geom r).1, (geom r).2.1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (size r) 2))⟩, ?_, ?_⟩
  · intro p hp r hit
    obtain ⟨s, hs, hps⟩ := limits p hp r hit
    exact interior_subset ((geom r).2.2.1 s hs hps)
  · intro r
    exact ⟨E r, cost r, fun i hi out => ⟨(safe r i hi out).1,
      (geom r).2.2.2 i (Finset.mem_sdiff.mpr ⟨hi, out⟩)⟩⟩

/-- Finite panel charts can certify the limit coverage needed for a
group rank. Only charts whose closed domain contains the limiting
rank contribute their panel and cut frontiers. -/
theorem group_event_limits_in_charts {α κ : Type} [TopologicalSpace α]
    (prefixAt : α → Region) (charts : Finset κ) {fixed : Region} (closedFixed : IsClosed fixed)
    (domain : κ → Set α) (closedDomain : ∀ j ∈ charts, IsClosed (domain j))
    (motion : κ → Motion) (valid : ∀ j ∈ charts, (motion j).valid)
    (clock : κ → α → ℝ) (continuousClock : ∀ j ∈ charts, Continuous (clock j))
    (cover : ∀ p r, p ∈ frontier (prefixAt r) → p ∈ fixed ∨
      ∃ j ∈ charts, r ∈ domain j ∧ p ∈ (motion j).cutAt (clock j r)) :
    ∀ p r, (p, r) ∈ closure (prefixEvents prefixAt) → p ∈ fixed ∨
      ∃ j ∈ charts, r ∈ domain j ∧
        p ∈ frontier (motion j).region ∪ (motion j).cutAt (clock j r) := by
  let event (j : κ) : Set (Point × α) :=
    {q | q.2 ∈ domain j ∧ q.1 ∈ (motion j).cutAt (clock j q.2)}
  let all : Set (Point × α) := Prod.fst ⁻¹' fixed ∪ ⋃ j ∈ charts, closure (event j)
  have closedAll : IsClosed all :=
    (closedFixed.preimage continuous_fst).union (isClosed_biUnion_finset fun _ _ => isClosed_closure)
  have subset : prefixEvents prefixAt ⊆ all := by
    rintro ⟨p, r⟩ atEvent
    rcases cover p r atEvent with onFixed | ⟨j, hj, hr, level⟩
    · exact Or.inl onFixed
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, subset_closure ⟨hr, level⟩⟩)
  intro p r hp
  rcases closure_minimal subset closedAll hp with onFixed | onChart
  · exact Or.inl onFixed
  · obtain ⟨j, hj, hit⟩ := Set.mem_iUnion₂.mp onChart
    have inDomain := closure_minimal
      (show event j ⊆ Prod.snd ⁻¹' domain j from fun _ h => h.1)
      ((closedDomain j hj).preimage continuous_snd) hit
    have atLevel : (p, r) ∈ closure {q : Point × α | q.1 ∈ (motion j).cutAt (clock j q.2)} :=
      closure_mono (show event j ⊆ _ from fun _ h => h.2) hit
    exact Or.inr ⟨j, hj, inDomain, panel_level_limit (valid j hj) (clock j) (continuousClock j hj) atLevel⟩

/-- Read an actual strip at a real rank. On a cyclic strip this reads
an anchor sublevel, so the parameter need not name an attained anchor. -/
def stripRankReading {s : ℕ} : Index s → ℝ → Tick → Prop
  | .inl path => pathReading path
  | .inr cycle => fun r => occupies cycle (part cycle {x | anchor cycle x ≤ r})

theorem strip_rank_reading_mono {s : ℕ} (i : Index s) {r t : ℝ} (le : r ≤ t) (a : Tick) :
    stripRankReading i r a → stripRankReading i t a := by
  cases i with
  | inl path =>
    rintro ⟨x, hx, hRank, j, hj, eq⟩
    exact ⟨x, hx, hRank.trans le, j, hj, eq⟩
  | inr cycle =>
    rintro ⟨x, ⟨hx, hRank⟩, j, hj, eq⟩
    change anchor cycle (time x) ≤ r at hRank
    exact ⟨x, ⟨hx, hRank.trans le⟩, j, hj, eq⟩

theorem cycle_rank_reading_at_anchor {s : ℕ} {c : Cycle s} (reg : Regular c) (t : ℝ) :
    stripRankReading (.inr c) (anchor c t) = readAt (.inr c) t := by
  have eq : upto c t = {x | anchor c x ≤ anchor c t} :=
    Set.ext fun _ => upto_iff_anchor_le reg
  change occupies c (part c {x | anchor c x ≤ anchor c t}) =
    occupies c (part c (upto c t))
  rw [eq]

/-- Two events tied by the old prefix tests stay tied at every real
rank cutoff, including cutoffs between attained anchors. -/
theorem cycle_rank_reading_sync {s : ℕ} {c : Cycle s} (reg : Regular c) {a b : Tick}
    (sync : ∀ t, readAt (.inr c) t a ↔ readAt (.inr c) t b) (r : ℝ) :
    stripRankReading (.inr c) r a ↔ stripRankReading (.inr c) r b := by
  have moves {a b : Tick} (sync : ∀ t, readAt (.inr c) t a → readAt (.inr c) t b) :
      stripRankReading (.inr c) r a → stripRankReading (.inr c) r b := by
    rintro ⟨x, ⟨baseX, rankX⟩, j, hj, eq⟩
    change anchor c (time x) ≤ r at rankX
    have reads : stripRankReading (.inr c) (anchor c (time x)) a :=
      ⟨x, ⟨baseX, show anchor c (time x) ≤ anchor c (time x) from le_rfl⟩, j, hj, eq⟩
    rw [cycle_rank_reading_at_anchor reg] at reads
    have kept := sync (time x) reads
    rw [← cycle_rank_reading_at_anchor reg] at kept
    exact strip_rank_reading_mono (.inr c) rankX b kept
  exact ⟨moves fun t => (sync t).mp, moves fun t => (sync t).mpr⟩

/-- Ranked strip prefixes have the same uniform interval bound as the
original time-indexed sweep. This includes ranks in the gaps between
anchors and requires no enumeration of the blocks. -/
theorem strip_rank_intervals {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} {v : Fin m} {i : Index s} (hs : 0 < s) (h : presents r X)
    (hi : i ∈ members X v) (t : ℝ) :
    (∀ a, stripRankReading i t a → a ∈ states r) ∧
      intervals (stripRankReading i t) ((s+1)*(base s)^m) := by
  have original := strip_intervals hs h hi
  rcases hi with ⟨p, hp, rfl⟩ | ⟨c, hc, rfl⟩
  · exact ⟨prefix_state h (Or.inl ⟨p, hp, rfl⟩) t, original.2 t⟩
  · have reg := (h.1.1 v).cycles.regular c hc
    have hc' : (.inr c : Index s) ∈ members X v := Or.inr ⟨c, hc, rfl⟩
    obtain ⟨W, fin, count, band, exactRows⟩ := prefix_rank_rows reg t
    refine ⟨?_, ⟨W, fin, count.trans (Nat.mul_le_mul_left _ original.1), band, exactRows⟩⟩
    intro a
    rintro ⟨x, ⟨inBase, _⟩, j, hj, eq⟩
    exact whole_state h hc' a ((whole_cycle _ _).mpr ⟨x, inBase, j, hj, eq⟩)

theorem strip_rank_prefix_geometry {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} {v : Fin m} {i : Index s} (hs : 0 < s) (h : presents r X)
    (hi : i ∈ members X v) (t : ℝ) :
    IsRegion (sweep A (stripRankReading i t)) ∧
      sides (sweep A (stripRankReading i t)) ≤ 32*((s+1)*(base s)^m)^2 :=
  let data := strip_rank_intervals hs h hi t
  sweep_complexity r data.1 data.2

end Lax610153Proofs
