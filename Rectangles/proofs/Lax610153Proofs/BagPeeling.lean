import Lax610153.TileGroups
import Lax610153.SegmentTrees
import Lax610153Proofs.RimBoundary
import Lax610153Proofs.RimSeparator

/-!
# Realizing supported binary tile partitions as region trees
-/

namespace Lax610153Proofs
open Lax610153.PlanarBags

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.SegmentTrees
open scoped Classical

/-- All edges crossing the selected tiles are incident to at most `k`
tiles of the original tiling. A point contact does not count as an edge. -/
def SupportedTiles (tiles A : Finset Region) (k : ℕ) : Prop :=
  ∃ K ⊆ tiles, K.card ≤ k ∧
    ∀ R ∈ A, ∀ Q ∈ tiles, Q ∉ A →
      (∃ e : Segment, points e ⊆ R ∩ Q) → R ∈ K ∨ Q ∈ K

/-- A binary partition of selected tiles. Each node's support concerns
its boundary against the original tiling, so ancestor boundaries stay
included when we split a region further. -/
inductive BagPeeling (tiles : Finset Region) (k : ℕ) : Finset Region → Prop
  | leaf {R : Region} : R ∈ tiles → SupportedTiles tiles {R} k → BagPeeling tiles k {R}
  | split {A B : Finset Region} : Disjoint A B → SupportedTiles tiles (A ∪ B) k →
      BagPeeling tiles k A → BagPeeling tiles k B → BagPeeling tiles k (A ∪ B)

theorem bag_peeling_subset {tiles A : Finset Region} {k : ℕ} (tree : BagPeeling tiles k A) :
    A ⊆ tiles := by
  induction tree with
  | leaf member _ => exact Finset.singleton_subset_iff.mpr member
  | split _ _ _ _ left right => exact Finset.union_subset left right

theorem bag_peeling_nonempty {tiles A : Finset Region} {k : ℕ} (tree : BagPeeling tiles k A) :
    A.Nonempty := by
  induction tree with
  | leaf => exact Finset.singleton_nonempty _
  | split _ _ _ _ left _ => exact left.mono Finset.subset_union_left

theorem bag_peeling_supported {tiles A : Finset Region} {k : ℕ} (tree : BagPeeling tiles k A) :
    SupportedTiles tiles A k := by
  cases tree with
  | leaf _ support => exact support
  | split _ support _ _ => exact support

export Lax610153.TileGroups (tileUnion)

private theorem tile_mem_union {A : Finset Region} {R : Region} (mem : R ∈ A) : R ⊆ tileUnion A :=
  fun _ inside => Set.mem_iUnion₂.mpr ⟨R, mem, inside⟩

@[simp] theorem tileUnion_singleton (R : Region) : tileUnion {R} = R := by
  simp [tileUnion]

theorem tileUnion_union (A B : Finset Region) : tileUnion (A ∪ B) = tileUnion A ∪ tileUnion B := by
  ext x
  simp only [tileUnion, Set.mem_iUnion₂, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨T, inA | inB, hit⟩
    · exact Or.inl ⟨T, inA, hit⟩
    · exact Or.inr ⟨T, inB, hit⟩
  · rintro (⟨T, inA, hit⟩ | ⟨T, inB, hit⟩)
    · exact ⟨T, Or.inl inA, hit⟩
    · exact ⟨T, Or.inr inB, hit⟩

theorem tileUnion_region (A : Finset Region) (reg : ∀ T ∈ A, IsRegion T) : IsRegion (tileUnion A) := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, (fun j => Fin.elim0 j), by simp [tileUnion]⟩
  | @insert R A fresh ih =>
    rw [tileUnion, Finset.set_biUnion_insert]
    exact region_union (reg R (Finset.mem_insert_self _ _))
      (ih (fun T hT => reg T (Finset.mem_insert_of_mem hT)))

private theorem tileUnion_closure (A : Finset Region) (reg : ∀ T ∈ A, IsRegion T) :
    closure (⋃ T ∈ A, interior T) = tileUnion A := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (region_isClosed (tileUnion_region A reg))
    intro x hx
    obtain ⟨T, hT, h⟩ := Set.mem_iUnion₂.mp hx
    exact tile_mem_union hT (interior_subset h)
  · intro x hx
    obtain ⟨T, hT, h⟩ := Set.mem_iUnion₂.mp hx
    have sub : interior T ⊆ ⋃ U ∈ A, interior U := fun _ y => Set.mem_iUnion₂.mpr ⟨T, hT, y⟩
    exact closure_mono sub ((region_closure_interior (reg T hT)).symm ▸ h)

theorem tileUnion_disjoint_interiors {tiles A B : Finset Region}
    (reg : ∀ T ∈ tiles, IsRegion T) (apart : (tiles : Set Region).PairwiseDisjoint interior)
    (left : A ⊆ tiles) (right : B ⊆ tiles) (disjoint : Disjoint A B) :
    Disjoint (interior (tileUnion A)) (interior (tileUnion B)) := by
  let U := ⋃ T ∈ A, interior T
  let V := ⋃ T ∈ B, interior T
  have separate : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨R, hR, px⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨Q, hQ, py⟩ := Set.mem_iUnion₂.mp hy
    have ne : R ≠ Q := fun eq => (Finset.disjoint_left.mp disjoint) hR (eq.symm ▸ hQ)
    exact Set.disjoint_left.mp (apart (left hR) (right hQ) ne) px py
  have openV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have disjointLeft := separate.closure_left openV
  have separateInt : Disjoint (interior (closure U)) V := disjointLeft.mono_left interior_subset
  have result := (separateInt.closure_right isOpen_interior).mono_right interior_subset
  rw [← tileUnion_closure A (fun T hT => reg T (left hT)),
    ← tileUnion_closure B (fun T hT => reg T (right hT))]
  exact result

private theorem tileUnion_children_distinct {A B : Finset Region}
    (regA : IsRegion (tileUnion A))
    (notEmptyA : A.Nonempty) (notEmptyB : B.Nonempty) (partition : Disjoint A B)
    (separate : Disjoint (interior (tileUnion A)) (interior (tileUnion B))) :
    tileUnion A ≠ tileUnion B := by
  intro eq
  have disjointSelf := separate
  rw [← eq] at disjointSelf
  have emptyInterior : interior (tileUnion A) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hx => Set.disjoint_left.mp disjointSelf hx hx
  have emptyA : tileUnion A = ∅ := by
    rw [← region_closure_interior regA, emptyInterior, closure_empty]
  have emptyB : tileUnion B = ∅ := eq.symm.trans emptyA
  obtain ⟨R, hR⟩ := notEmptyA
  obtain ⟨Q, hQ⟩ := notEmptyB
  have eqR : R = ∅ := Set.subset_empty_iff.mp (emptyA ▸ tile_mem_union hR)
  have eqQ : Q = ∅ := Set.subset_empty_iff.mp (emptyB ▸ tile_mem_union hQ)
  exact (Finset.disjoint_left.mp partition) hR ((eqR.trans eqQ.symm).symm ▸ hQ)

theorem supported_tiles_sides {P : Region} (reg : IsRegion P) {tiles A : Finset Region}
    (tileReg : ∀ T ∈ tiles, IsRegion T) (cover : tileUnion tiles = P)
    (apart : (tiles : Set Region).PairwiseDisjoint interior) (sub : A ⊆ tiles)
    {k u : ℕ} (size : ∀ T ∈ tiles, sides T ≤ u) (support : SupportedTiles tiles A k) :
    sides (tileUnion A) ≤ 2 * (sides P + k*u)^2 := by
  obtain ⟨K, hK, bound, cross⟩ := support
  have cost : (∑ R ∈ K, sides R) ≤ k*u := by
    calc
      _ ≤ ∑ _ ∈ K, u := Finset.sum_le_sum fun T hT => size T (hK hT)
      _ = K.card * u := by simp
      _ ≤ _ := Nat.mul_le_mul_right u bound
  exact (rim_boundary reg tiles A K tileReg cover apart sub hK cross).trans
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_left cost _) 2))

/-- Every node of a supported binary partition has the sides bound from
the original tiling. Charging the parent and its two children gives the
factor six in the region-tree budget. -/
theorem bag_peeling_region_tree {P : Region} (reg : IsRegion P) {tiles A : Finset Region}
    (tileReg : ∀ T ∈ tiles, IsRegion T) (cover : tileUnion tiles = P)
    (apart : (tiles : Set Region).PairwiseDisjoint interior)
    {k u : ℕ} (size : ∀ T ∈ tiles, sides T ≤ u) (tree : BagPeeling tiles k A) :
    RegionTree (6 * (sides P + k*u)^2) (tileUnion A) (A : Set Region) := by
  let budget := 6 * (sides P + k*u)^2
  have width {H : Finset Region} (t : BagPeeling tiles k H) :
      sides (tileUnion H) ≤ 2 * (sides P + k*u)^2 :=
    supported_tiles_sides reg tileReg cover apart (bag_peeling_subset t) size (bag_peeling_supported t)
  change RegionTree budget (tileUnion A) (A : Set Region)
  induction tree with
  | @leaf R member support =>
    rw [tileUnion_singleton, Finset.coe_singleton]
    have bound := width (BagPeeling.leaf member support)
    rw [tileUnion_singleton] at bound
    exact .leaf _ (tileReg R member) (by dsimp [budget]; omega)
  | @split A B disjoint support left right ihLeft ihRight =>
    have subA := bag_peeling_subset left
    have subB := bag_peeling_subset right
    have regA := tileUnion_region A (fun R hR => tileReg R (subA hR))
    have sep := tileUnion_disjoint_interiors tileReg apart subA subB disjoint
    have ne := tileUnion_children_distinct regA
      (bag_peeling_nonempty left) (bag_peeling_nonempty right) disjoint sep
    let children : Finset Region := insert (tileUnion A) {tileUnion B}
    let leaves (U : Region) : Set Region := if U = tileUnion A then A else B
    have leafUnion : (⋃ U ∈ children, leaves U) = (↑(A ∪ B) : Set Region) := by
      rw [show children = insert (tileUnion A) {tileUnion B} from rfl, Finset.set_biUnion_insert]
      simp [leaves, Ne.symm ne]
    rw [← leafUnion]
    refine .split _ children leaves (tileUnion_region _ (fun R hR =>
      tileReg R (Finset.union_subset subA subB hR))) (Finset.insert_nonempty _ _) ?_ ?_ ?_ ?_
    · rw [show children = insert (tileUnion A) {tileUnion B} from rfl, Finset.set_biUnion_insert]
      simp [tileUnion_union]
    · rw [show children = insert (tileUnion A) {tileUnion B} from rfl, Finset.coe_insert,
        Finset.coe_singleton]
      apply (Set.pairwiseDisjoint_singleton (tileUnion B) interior).insert
      intro U hU _
      rw [Set.mem_singleton_iff.mp hU]
      exact sep
    · have notMem : tileUnion A ∉ ({tileUnion B} : Finset Region) :=
        fun h => ne (Finset.mem_singleton.mp h)
      change _ + (∑ U ∈ insert (tileUnion A) {tileUnion B}, sides U) ≤ budget
      rw [Finset.sum_insert notMem, Finset.sum_singleton]
      have parent := width (BagPeeling.split disjoint support left right)
      have leftWidth := width left
      have rightWidth := width right
      dsimp [budget]
      omega
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hU
      · simpa only [leaves, if_pos rfl] using ihLeft
      · obtain rfl := Finset.mem_singleton.mp hU
        simpa only [leaves, if_neg (Ne.symm ne)] using ihRight


section BagSupport

open SimpleGraph

private theorem reachable_occurrence_avoiding {N V : Type*} {T : SimpleGraph N}
    {bag : N → Finset V} {vertex : V} {x a b : N}
    (connected : (T.induce {n | vertex ∈ bag n}).Preconnected)
    (notAt : vertex ∉ bag x) (atA : vertex ∈ bag a) (atB : vertex ∈ bag b)
    (aNe : a ≠ x) (bNe : b ≠ x) :
    (T.induce {n | n ≠ x}).Reachable ⟨a, aNe⟩ ⟨b, bNe⟩ := by
  let without : (T.induce {n | vertex ∈ bag n}) →g (T.induce {n | n ≠ x}) :=
    ⟨fun n => ⟨n.1, fun eq => notAt (eq ▸ n.2)⟩, fun adj => adj⟩
  exact (connected ⟨a, atA⟩ ⟨b, atB⟩).map without

/-- Suppose a selection takes whole branches at one bag location.
Each adjacency crossing the selection has an endpoint whose graph
vertex occurs at that bag. Pulling the bag back to the original tiles
gives a support of size at most the bag size. -/
theorem bag_branch_support {N V : Type*} {G : SimpleGraph V} {T : SimpleGraph N}
    {bag : N → Finset V} (decomp : RimTreeDecomposition G T bag)
    (tiles A : Finset Region) (sub : A ⊆ tiles)
    (vertex : Region → V) (injective : Set.InjOn vertex (tiles : Set Region))
    (home : V → N) (assigned : ∀ R ∈ tiles, vertex R ∈ bag (home (vertex R)))
    (physical : ∀ R ∈ tiles, ∀ Q ∈ tiles, R ≠ Q →
      (∃ e : Segment, points e ⊆ R ∩ Q) → G.Adj (vertex R) (vertex Q))
    (x : N) {k : ℕ} (size : (bag x).card ≤ k)
    (stable : ∀ R ∈ tiles, ∀ Q ∈ tiles, ∀ (r : home (vertex R) ≠ x) (q : home (vertex Q) ≠ x),
      (T.induce {n | n ≠ x}).Reachable ⟨home (vertex R), r⟩ ⟨home (vertex Q), q⟩ →
      (R ∈ A ↔ Q ∈ A)) :
    SupportedTiles tiles A k := by
  let support := tiles.filter fun R => vertex R ∈ bag x
  have supportedIn : support ⊆ tiles := Finset.filter_subset _ _
  have maps : Set.MapsTo vertex (support : Set Region) (bag x : Set V) :=
    fun _ hR => (Finset.mem_filter.mp hR).2
  have bound := (Finset.card_le_card_of_injOn vertex maps
    (injective.mono (fun _ hR => supportedIn hR))).trans size
  refine ⟨support, supportedIn, bound, ?_⟩
  intro R hR Q hQ outside contact
  have ne : R ≠ Q := fun eq => outside (eq ▸ hR)
  have adj := physical R (sub hR) Q hQ ne contact
  by_contra h
  have noR : vertex R ∉ bag x := fun member =>
    h (Or.inl (Finset.mem_filter.mpr ⟨sub hR, member⟩))
  have noQ : vertex Q ∉ bag x := fun member =>
    h (Or.inr (Finset.mem_filter.mpr ⟨hQ, member⟩))
  obtain ⟨z, atR, atQ⟩ := decomp.covered adj
  have zNe : z ≠ x := fun eq => noR (eq ▸ atR)
  have rNe : home (vertex R) ≠ x := fun eq => noR (eq ▸ assigned R (sub hR))
  have qNe : home (vertex Q) ≠ x := fun eq => noQ (eq ▸ assigned Q hQ)
  have left := reachable_occurrence_avoiding (decomp.connected (vertex R)) noR
    (assigned R (sub hR)) atR rNe zNe
  have right := reachable_occurrence_avoiding (decomp.connected (vertex Q)) noQ
    (assigned Q hQ) atQ qNe zNe
  exact outside ((stable R (sub hR) Q hQ rNe qNe (left.trans right.symm)).mp hR)

end BagSupport

end Lax610153Proofs
