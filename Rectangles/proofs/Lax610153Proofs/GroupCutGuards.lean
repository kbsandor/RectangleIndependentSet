import Lax610153Proofs.GroupDivision
import Lax610153Proofs.EntryPath
import Lax610153Proofs.TreeGraft

/-! Rank guards used for ties and for marks on seams. -/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.SweepCharges Lax610153.SegmentTrees
open scoped Classical

private theorem extreme_guard {α : Type} [LinearOrder α]
    (I : Finset α) (guard : α → Region) {k : ℕ}
    (bounded : ∀ r ∈ I, IsRegion (guard r) ∧ sides (guard r) ≤ k) (latest : Bool) :
    ∃ K : Region, IsRegion K ∧ sides K ≤ k ∧
      (∀ r ∈ I, ∃ s ∈ I, guard s ⊆ K ∧ if latest then r ≤ s else s ≤ r) ∧
      (∀ Q : Region, (∀ r ∈ I, Disjoint Q (guard r)) → Disjoint Q K) := by
  rcases I.eq_empty_or_nonempty with e | n
  · exact ⟨∅, group_empty_region, by simp [group_empty_sides], by simp [e], by simp⟩
  cases latest
  · let s := I.min' n
    have hs : s ∈ I := I.min'_mem n
    exact ⟨guard s, (bounded s hs).1, (bounded s hs).2,
      fun r hr => ⟨s, hs, Set.Subset.rfl, I.min'_le r hr⟩, fun Q avoid => avoid s hs⟩
  · let s := I.max' n
    have hs : s ∈ I := I.max'_mem n
    exact ⟨guard s, (bounded s hs).1, (bounded s hs).2,
      fun r hr => ⟨s, hs, Set.Subset.rfl, I.le_max' r hr⟩, fun Q avoid => avoid s hs⟩

/-- Only the guards at a slab's two ends are needed to separate its
interior marks in rank order from every selected cut. Distinct cut ranks
can give the same closed prefix. The extrema still choose the correct
guard on each side. -/
theorem group_slab_guards {α : Type} [LinearOrder α] (U : Finset α)
    (prefixAt guard : α → Region) (rank : Point → α) {T : Region} {k : ℕ}
    (data : ∀ r ∈ U, IsRegion (guard r) ∧ sides (guard r) ≤ k)
    (side : ∀ r ∈ U, interior T ⊆ interior (prefixAt r) ∨ Disjoint (interior T) (prefixAt r))
    {M : Finset Point}
    (before : ∀ p ∈ M, ∀ r ∈ U, p ∉ guard r → p ∈ interior (prefixAt r) → rank p < r)
    (after : ∀ p ∈ M, ∀ r ∈ U, p ∉ guard r → p ∉ prefixAt r → r < rank p) :
    ∃ H : Region, IsRegion H ∧ sides H ≤ 8*k^2 ∧
      (∀ r ∈ U, (∀ p ∈ M, p ∈ interior T → p ∉ H → rank p < r) ∨
        (∀ p ∈ M, p ∈ interior T → p ∉ H → r < rank p)) ∧
      (∀ Q : Region, (∀ r ∈ U, Disjoint Q (guard r)) → Disjoint Q H) := by
  let earlier := U.filter fun r => Disjoint (interior T) (prefixAt r)
  let later := U.filter fun r => interior T ⊆ interior (prefixAt r)
  obtain ⟨X, regX, costX, geomX, safeX⟩ :=
    extreme_guard earlier guard (fun r h => data r (Finset.mem_filter.mp h).1) true
  obtain ⟨Y, regY, costY, geomY, safeY⟩ :=
    extreme_guard later guard (fun r h => data r (Finset.mem_filter.mp h).1) false
  refine ⟨X ∪ Y, region_union regX regY, ?_, ?_, ?_⟩
  · calc
      _ ≤ 2*(sides X + sides Y)^2 := union_sides regX regY
      _ ≤ 2*(k+k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add costX costY) 2)
      _ = 8*k^2 := by ring
  · intro r hr
    rcases side r hr with stays | misses
    · left
      intro p hp inT avoids
      obtain ⟨s, hs, sub, le⟩ := geomY r (Finset.mem_filter.mpr ⟨hr, stays⟩)
      obtain ⟨inU, lhs⟩ := Finset.mem_filter.mp hs
      exact (before p hp s inU (fun mem => avoids (Or.inr (sub mem))) (lhs inT)).trans_le le
    · right
      intro p hp inT avoids
      obtain ⟨s, hs, sub, le⟩ := geomX r (Finset.mem_filter.mpr ⟨hr, misses⟩)
      obtain ⟨inU, rhs⟩ := Finset.mem_filter.mp hs
      exact le.trans_lt (after p hp s inU (fun mem => avoids (Or.inl (sub mem)))
        (fun mem => Set.disjoint_left.mp rhs inT mem))
  · intro Q safe
    exact Set.disjoint_union_right.mpr
      ⟨safeX Q (fun r h => safe r (Finset.mem_filter.mp h).1),
        safeY Q (fun r h => safe r (Finset.mem_filter.mp h).1)⟩

private theorem guard_split {T H : Region} (regT : IsRegion T) (regH : IsRegion H)
    {w : ℕ} (cost : sides T + sides (closure (T \ H)) +
      sides (closure (interior (T ∩ H))) ≤ w) :
    RegionTree w T ({closure (T \ H), closure (interior (T ∩ H))} : Set Region) := by
  let X := closure (T \ H)
  let Y := closure (interior (T ∩ H))
  have inT : Y ⊆ T := closure_minimal (interior_subset.trans Set.inter_subset_left)
    (region_isClosed regT)
  have xInT : X ⊆ T := closure_minimal Set.sdiff_subset (region_isClosed regT)
  have cover : X ∪ Y = T := by
    apply Set.Subset.antisymm (Set.union_subset xInT inT)
    rw [← region_closure_interior regT]
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro p hp
    by_cases inH : p ∈ H
    · apply Or.inr
      rw [interior_inter]
      apply isOpen_interior.inter_closure
      exact ⟨hp, (region_closure_interior regH).symm ▸ inH⟩
    · exact Or.inl (subset_closure ⟨interior_subset hp, inH⟩)
  have apart : Disjoint (interior X) (interior Y) :=
    (slab_interior_avoids regH).mono_right
      (interior_subset.trans (closure_minimal (interior_subset.trans Set.inter_subset_right)
        (region_isClosed regH)))
  have regX := region_slab regT regH
  have regY := clip_region regT regH
  change sides T + sides X + sides Y ≤ w at cost
  change RegionTree w T ({X, Y} : Set Region)
  by_cases eq : X = Y
  · have eqT : X = T := by simpa only [← eq, Set.union_self] using cover
    rw [← eq, Set.insert_eq_of_mem (Set.mem_singleton X), eqT]
    exact RegionTree.leaf _ regT (by omega)
  let C : Finset Region := insert X {Y}
  have leafSet : (⋃ R ∈ C, ({R} : Set Region)) = {X, Y} := by
    ext R
    simp [C, or_comm]
  rw [← leafSet]
  refine RegionTree.split _ C (fun R => {R}) regT (by simp [C]) ?_ ?_ ?_ ?_
  · simpa [C, Finset.set_biUnion_insert] using cover
  · rw [show C = insert X {Y} from rfl, Finset.coe_insert, Finset.coe_singleton]
    apply (Set.pairwiseDisjoint_singleton Y interior).insert
    intro Q hQ _
    rwa [Set.mem_singleton_iff.mp hQ]
  · have notMem : X ∉ ({Y} : Finset Region) := fun mem => eq (Finset.mem_singleton.mp mem)
    change sides T + (∑ R ∈ insert X {Y}, sides R) ≤ w
    rw [Finset.sum_insert notMem, Finset.sum_singleton, ← Nat.add_assoc]
    exact cost
  · intro R hR
    change R ∈ insert X ({Y} : Finset Region) at hR
    rcases Finset.mem_insert.mp hR with rfl | hR
    · exact RegionTree.leaf _ regX (by omega)
    · obtain rfl := Finset.mem_singleton.mp hR
      exact RegionTree.leaf _ regY (by omega)

set_option maxHeartbeats 800000 in
/-- Select the ranks from finite marks and cut the whole group. A guard at
each selected rank covers seams and ties. Guard geometry and per-rank
segment charges are inputs, independent of the finite mark count. -/
theorem cuts_within_group {α ι : Type} [LinearOrder α]
    {S : ι → Segment} {V : Finset ι} {k d G : ℕ} {P : Region}
    (rank : Point → α) (prefixAt guard : α → Region) (M : Finset Point)
    (host : IsRegion P) (hostSides : sides P ≤ k) (hk : 1 ≤ k) (hG : 1 ≤ G)
    (data : ∀ r, IsRegion (prefixAt r) ∧ prefixAt r ⊆ P ∧ sides (prefixAt r) ≤ k ∧
      IsRegion (guard r) ∧ sides (guard r) ≤ k)
    (nested : Monotone prefixAt)
    (before : ∀ p ∈ M, ∀ r, p ∉ guard r → p ∈ interior (prefixAt r) → rank p < r)
    (after : ∀ p ∈ M, ∀ r, p ∉ guard r → p ∉ prefixAt r → r < rank p)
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
  obtain ⟨U, _, chosen, gap⟩ := mark_selection_separated M rank hG
  let cuts := U.image prefixAt
  have facts (R : Region) (hR : R ∈ cuts) : IsRegion R ∧ R ⊆ P ∧ sides R ≤ k := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR
    exact ⟨(data r).1, (data r).2.1, (data r).2.2.1⟩
  obtain ⟨F, number, parts, apart, cover, positions, peel⟩ :=
    slab_chain_peeling cuts host (fun R hR => (facts R hR).1)
      (fun R hR => (facts R hR).2.1) (by
        intro R hR T hT
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hR
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hT
        exact (le_total r s).imp (fun h => nested h) (fun h => nested h))
  have endpoint {A : Region} (hA : A ∈ insert ∅ (insert P cuts)) :
      IsRegion A ∧ sides A ≤ k := by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨group_empty_region, by simp [group_empty_sides]⟩
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨host, hostSides⟩
    · exact ⟨(facts A hA).1, (facts A hA).2.2⟩
  have slabBound (T : Region) (hT : T ∈ F) : sides T ≤ 8*k^2 := by
    obtain ⟨_, A, hA, B, hB, _, rfl⟩ := parts T hT
    calc
      _ ≤ 2*(sides A + sides B)^2 := slab_sides (endpoint hA).1 (endpoint hB).1
      _ ≤ 2*(k+k)^2 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.add_le_add (endpoint hA).2 (endpoint hB).2) 2)
      _ = 8*k^2 := by ring
  choose! H bound using fun T hT => group_slab_guards U prefixAt guard rank
    (fun r _ => (data r).2.2.2) (fun r hr => positions T hT _ (Finset.mem_image_of_mem _ hr))
    (M := M) (fun p hp r _ => before p hp r) (fun p hp r _ => after p hp r)
  choose! bad price safe using loss
  let E := U.biUnion bad
  have costE : E.card ≤ k*d*U.card := by
    simpa only [Nat.mul_comm U.card] using
      Finset.card_biUnion_le_card_mul U bad (k*d) (fun r _ => price r)
  let active (T : Region) := closure (T \ H T)
  let blocked (T : Region) := closure (interior (T ∩ H T))
  let W := F.image active
  let Y : Set Region := ⋃ T ∈ F, {active T, blocked T}
  let width := 192*k^2 + 8*k^2 + 4*(16*k^2)^2
  have newSides (T : Region) (hT : T ∈ F) :
      sides (active T) ≤ 2*(16*k^2)^2 ∧ sides (blocked T) ≤ 2*(16*k^2)^2 := by
    have add : sides T + sides (H T) ≤ 16*k^2 := by
      have ht := slabBound T hT
      have hh := (bound T hT).2.1
      omega
    have hpow := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left add 2)
    exact ⟨(slab_sides (parts T hT).1 (bound T hT).1).trans hpow,
      (clip_sides (parts T hT).1 (bound T hT).1).trans hpow⟩
  refine ⟨U, W, E, Y, chosen, costE, Finset.card_image_le.trans
    (number.trans (Nat.add_le_add_right Finset.card_image_le 1)), ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact Set.mem_iUnion₂.mpr ⟨T, hT, Set.mem_insert _ _⟩
  · intro R hR
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    have regT := (parts T hT).1
    have regH := (bound T hT).1
    have inT : active T ⊆ T := closure_minimal Set.sdiff_subset (region_isClosed regT)
    have avoids : Disjoint (interior (active T)) (H T) := slab_interior_avoids regH
    refine ⟨region_slab regT regH, (newSides T hT).1, gap _ (Finset.filter_subset _ _) ?_⟩
    intro r hr
    exact ((bound T hT).2.2.1 r hr).imp
      (fun left p hp => left p (Finset.mem_filter.mp hp).1
        (interior_mono inT (Finset.mem_filter.mp hp).2)
        (fun hit => Set.disjoint_left.mp avoids (Finset.mem_filter.mp hp).2 hit))
      (fun right p hp => right p (Finset.mem_filter.mp hp).1
        (interior_mono inT (Finset.mem_filter.mp hp).2)
        (fun hit => Set.disjoint_left.mp avoids (Finset.mem_filter.mp hp).2 hit))
  · have tree := slab_tree (group_peeling_width hk peel hostSides (fun R hR => (facts R hR).2.2))
    apply tree_graft (widen_tree tree (show 192*k^2 ≤ width by dsimp [width]; omega))
      (fun T => {active T, blocked T})
    intro T hT
    apply guard_split (parts T hT).1 (bound T hT).1
    have ht := slabBound T hT
    obtain ⟨ha, hb⟩ := newSides T hT
    have mult : 4*(16*k^2)^2 = 2*(16*k^2)^2 + 2*(16*k^2)^2 := by ring
    change sides T + sides (active T) + sides (blocked T) ≤ width
    dsimp [width]
    omega
  · intro i hi live inside
    have respectsCut (r : α) (hr : r ∈ U) := safe r i hi
      (fun badR => live (Finset.mem_biUnion.mpr ⟨r, hr, badR⟩))
    have pointSlab (p : Point) (hp : p ∈ points (S i)) : ∃ T ∈ F, p ∈ interior T := by
      have inUnion : p ∈ ⋃ T ∈ F, T := cover.symm ▸ interior_subset (inside hp)
      obtain ⟨T, hT, inT⟩ := Set.mem_iUnion₂.mp inUnion
      obtain ⟨_, A, hA, B, hB, _, eq⟩ := parts T hT
      have atEnd {A : Region} (hA : A ∈ insert ∅ (insert P cuts)) :
          p ∈ interior A ∨ p ∉ A := by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Or.inr (Set.notMem_empty p)
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Or.inl (inside hp)
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
        exact (respectsCut r hr).1.imp (fun sub => sub hp) (fun dis => Set.disjoint_left.mp dis hp)
      rw [eq] at inT
      exact ⟨T, hT, eq.symm ▸ group_open_slab (endpoint hA).1 (endpoint hB).1
        (atEnd hA) (atEnd hB) inT⟩
    obtain ⟨T, hT, _⟩ := connected_tile (segment_connected (S i)) (segment_nonempty (S i))
      apart pointSlab
    have clear := (bound T hT.1).2.2.2 (points (S i))
      (fun r hr => (respectsCut r hr).2)
    refine ⟨active T, Finset.mem_image_of_mem _ hT.1, ?_⟩
    intro p hp
    have out : p ∉ H T := Set.disjoint_left.mp clear hp
    exact group_open_slab (parts T hT.1).1 (bound T hT.1).1
      (Or.inl (hT.2 hp)) (Or.inr out) (subset_closure ⟨interior_subset (hT.2 hp), out⟩)

end Lax610153Proofs
