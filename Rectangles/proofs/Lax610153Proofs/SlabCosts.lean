import Lax610153Proofs.SlabChain
import Lax610153Proofs.StripPartition

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Panels Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Versions (Record base)
open scoped Classical

private theorem strict_slab_point {R S : Region} (closedR : IsClosed R) (closedS : IsClosed S)
    {p : Point} (atR : p ∈ interior R ∨ p ∉ R) (atS : p ∈ interior S ∨ p ∉ S)
    (hp : p ∈ closure (R \ S)) : p ∈ interior (closure (R \ S)) := by
  have inR : p ∈ R := closure_minimal Set.sdiff_subset closedR hp
  have d : Disjoint (R \ S) (interior S) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  have outS : p ∉ S := atS.resolve_left (Set.disjoint_left.mp (d.closure_left isOpen_interior) hp)
  have openPart : IsOpen (interior R ∩ Sᶜ) := isOpen_interior.inter closedS.isOpen_compl
  have sub : interior R ∩ Sᶜ ⊆ closure (R \ S) :=
    fun _ q => subset_closure ⟨interior_subset q.1, q.2⟩
  exact (interior_maximal sub openPart) ⟨atR.resolve_right fun no => no inR, outS⟩

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s}

/-- The selected prefix events cut an actual strip into a binary peeling
partition. The two end slabs use the same rectangle count as internal
slabs. A point strictly on one side of every chosen cut belongs to the
interior of exactly one slab. -/
theorem whole_slab_partition (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v)
    (U : Finset ℝ) :
    let cuts := U.image (portion A i)
    let k := (s+1)*(base s)^m
    ∃ V : Finset Region,
      SlabPeeling cuts (zone A i) V ∧ V.card ≤ U.card+1 ∧
      (⋃ T ∈ V, T) = zone A i ∧ (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, ∀ t ∈ U, interior T ⊆ interior (portion A i t) ∨
        Disjoint (interior T) (portion A i t)) ∧
      (∀ T ∈ V, IsRegion T ∧ sides T ≤ 128*k^2) ∧
      (∀ p ∈ interior (zone A i),
        (∀ t ∈ U, p ∈ interior (portion A i t) ∨ p ∉ portion A i t) →
        ∃! T, T ∈ V ∧ p ∈ interior T) := by
  dsimp only
  let cuts := U.image (portion A i)
  let k := (s+1)*(base s)^m
  let P := zone A i
  let ends : Finset Region := insert ∅ (insert P cuts)
  obtain ⟨host, _, comparable, prefixData, _⟩ := whole_geometry hs h hi
  have cutData : ∀ R ∈ cuts, IsRegion R := by
    intro R hR
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
    exact (prefixData t).1
  have cutSub : ∀ R ∈ cuts, R ⊆ P := by
    intro R hR
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
    exact portion_subset h hi t
  have cutOrder : ∀ R ∈ cuts, ∀ S ∈ cuts, R ⊆ S ∨ S ⊆ R := by
    intro R hR S hS
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
    exact comparable t u
  obtain ⟨V, count, pieces, apart, cover, positions, tree⟩ :=
    slab_chain_peeling cuts host cutData cutSub cutOrder
  have rowBound : rows i ≤ k :=
    (strip_intervals hs h hi).1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have endBoxes (R : Region) (hR : R ∈ ends) :
      ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2*k ∧ (∀ Q ∈ F, proper Q) ∧ R = area F := by
    change R ∈ insert ∅ (insert P cuts) at hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact ⟨∅, Set.finite_empty, by simp, by simp, by simp [area]⟩
    rcases Finset.mem_insert.mp hR with rfl | hR
    · obtain ⟨F, fin, price, propF, eq⟩ := sweep_boxes r (whole_state h hi) (whole_intervals h hi)
      exact ⟨F, fin, price.trans (Nat.mul_le_mul_left _ rowBound), propF, eq⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hR
      exact sweep_boxes r (prefix_state h hi t) ((strip_intervals hs h hi).2 t)
  have endClosed (R : Region) (hR : R ∈ ends) : IsClosed R := by
    change R ∈ insert ∅ (insert P cuts) at hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact isClosed_empty
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact region_isClosed host
    · exact region_isClosed (cutData R hR)
  refine ⟨V, tree, count.trans (Nat.add_le_add_right Finset.card_image_le 1), cover, apart, ?_, ?_, ?_⟩
  · intro T hT t ht
    exact positions T hT (portion A i t) (Finset.mem_image_of_mem _ ht)
  · intro T hT
    obtain ⟨region, R, hR, S, hS, _, eq⟩ := pieces T hT
    obtain ⟨F, finF, priceF, _, eqF⟩ := endBoxes S hS
    obtain ⟨G, finG, priceG, properG, eqG⟩ := endBoxes R hR
    refine ⟨region, ?_⟩
    rw [eq, eqF, eqG]
    have price := (rectangle_difference_complexity F G finF finG properG).2
    have sum : F.ncard + G.ncard ≤ 4*k := by omega
    calc
      _ ≤ 8*(F.ncard + G.ncard)^2 := price
      _ ≤ 8*(4*k)^2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left sum 2)
      _ = 128*k^2 := by ring
  · intro p hp strict
    have atEnd (R : Region) (hR : R ∈ ends) : p ∈ interior R ∨ p ∉ R := by
      change R ∈ insert ∅ (insert P cuts) at hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact Or.inr (Set.notMem_empty p)
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact Or.inl hp
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hR
        exact strict t ht
    have inUnion : p ∈ ⋃ T ∈ V, T := cover.symm ▸ interior_subset hp
    obtain ⟨T, hT, inT⟩ := Set.mem_iUnion₂.mp inUnion
    obtain ⟨_, R, hR, S, hS, _, eq⟩ := pieces T hT
    have inInt : p ∈ interior T := by
      rw [eq] at inT ⊢
      exact strict_slab_point (endClosed R hR) (endClosed S hS) (atEnd R hR) (atEnd S hS) inT
    refine ⟨T, ⟨hT, inInt⟩, ?_⟩
    rintro Q ⟨hQ, inQ⟩
    by_contra ne
    exact Set.disjoint_left.mp (apart hQ hT ne) inQ inInt

end Lax610153Proofs
