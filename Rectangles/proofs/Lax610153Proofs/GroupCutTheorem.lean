import Lax610153Proofs.GroupCutGuards
import Lax610153Proofs.GroupCutChain
import Lax610153Proofs.GroupCutSample
import Lax610153Proofs.GroupWitnesses
import Lax610153Proofs.GroupWitnessCount

/-!
# Cuts within a group

Sample the ordered prefixes once in a small open neighborhood of each
segment. The neighborhoods have pairwise disjoint projections on both
axes. A segment strictly between consecutive prefixes forces a frontier
crossing in its own neighborhood, charged to a coordinate of a corner.
The slabs between consecutive samples can therefore serve as guards.
-/
namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Lines
open Lax610153.SweepCharges Lax610153.SegmentTrees Lax610153.GroupSweep
open scoped Classical

variable {ι : Type} {S : ι → Segment} {V : Finset ι} {k d G : ℕ} {P : Region}

private theorem sample_with_ends (sweep : Swept S V k d P)
    (inside : ∀ i ∈ V, points (S i) ⊆ interior P)
    (B : ι → Region) (neighborhood : ∀ i ∈ V,
      IsOpen (B i) ∧ (B i).Nonempty ∧ B i ⊆ interior P) :
    ∃ D : Finset Region, ∅ ∈ D ∧ P ∈ D ∧
      (∀ A ∈ D, IsRegion A ∧ A ⊆ P ∧ sides A ≤ k) ∧
      (∀ A ∈ D, ∀ C ∈ D, A ⊆ C ∨ C ⊆ A) ∧
      (∀ A ∈ D, ∃ E : Finset ι, E.card ≤ k*d ∧ ∀ i ∈ V, i ∉ E → respects (S i) A) ∧
      (∀ i ∈ V, ∃ A ∈ D, ∃ z ∈ B i, z ∈ frontier A) := by
  obtain ⟨U,data,nested,charges,events⟩ := sample_group_prefixes sweep B neighborhood
  let D := insert (∅ : Region) (insert P U)
  have casesD (A : Region) (ha : A ∈ D) : A = ∅ ∨ A = P ∨ A ∈ U := by
    simpa only [D,Finset.mem_insert] using ha
  have info (A : Region) (ha : A ∈ D) : IsRegion A ∧ A ⊆ P ∧ sides A ≤ k := by
    rcases casesD A ha with rfl | rfl | h
    · exact ⟨group_empty_region,Set.empty_subset _,by simp [group_empty_sides]⟩
    · exact ⟨sweep.shape,Set.Subset.refl _,sweep.price⟩
    · exact data A h
  refine ⟨D,by simp [D],by simp [D],info,?_,?_,?_⟩
  · intro A ha C hc
    rcases casesD A ha with rfl | rfl | a
    · exact Or.inl (Set.empty_subset _)
    · exact Or.inr (info C hc).2.1
    rcases casesD C hc with rfl | rfl | c
    · exact Or.inr (Set.empty_subset _)
    · exact Or.inl (info A ha).2.1
    · exact nested A a C c
  · intro A ha
    rcases casesD A ha with rfl | rfl | a
    · exact ⟨∅,by simp,fun _ _ _ => Or.inr (by simp)⟩
    · exact ⟨∅,by simp,fun i hi _ => Or.inl (inside i hi)⟩
    · exact charges A a
  · intro i hi
    obtain ⟨A,hA,hit⟩ := events i hi
    exact ⟨A,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hA),hit⟩

set_option maxHeartbeats 1200000 in
/-- Lemma 4.3 for every finite set of interior marks. The only
geometric inputs are the sweep supplied by the tile group and the
noncollinearity of the segments. This includes marks on seams. -/
theorem cuts_within_swept_group (sweep : Swept S V k d P)
    (supports : (V : Set ι).Pairwise fun i j => ¬onLine (S i) (S j))
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hG : 1 ≤ G)
    (M : Finset Point) (marks : ∀ p ∈ M, p ∈ interior P) :
    let K := 18*k^2
    ∃ (u : ℕ) (W : Finset Region) (E : Finset ι) (Y : Set Region),
      G*u ≤ M.card ∧ E.card ≤ K*d*u ∧ W.card ≤ u+1 ∧
      (W : Set Region) ⊆ Y ∧
      (∀ T ∈ W, IsRegion T ∧ sides T ≤ 2*(16*K^2)^2 ∧
        (M.filter (· ∈ interior T)).card < G) ∧
      RegionTree (192*K^2 + 8*K^2 + 4*(16*K^2)^2) P Y ∧
      (∀ i ∈ V, i ∉ E → points (S i) ⊆ interior P →
        ∃ T ∈ W, points (S i) ⊆ interior T) := by
  intro K
  let T := V.filter fun i => points (S i) ⊆ interior P
  have sub : T ⊆ V := Finset.filter_subset _ _
  have inside (i : ι) (hi : i ∈ T) : points (S i) ⊆ interior P := (Finset.mem_filter.mp hi).2
  obtain ⟨B,boxes,apart⟩ := group_witnesses (V := T)
    (fun _ hi _ hj => supports (sub hi) (sub hj)) inside
  obtain ⟨D,empty,full,data,nested,charges,events⟩ :=
    sample_with_ends (sweep_of_subfamily sweep sub) inside B
      (fun i hi => ⟨(boxes i hi).1,(boxes i hi).2.1.nonempty,(boxes i hi).2.2.1⟩)
  obtain ⟨α,o,rank,L,R,cuts⟩ :=
    finite_prefix_brackets D empty full (fun A ha => (data A ha).2.1) nested
  obtain ⟨mono,bracket,sidesOf⟩ := cuts
  let guard := fun r => closure (R r \ L r)
  have reg (r : α) := region_slab (data _ (bracket r).2.1).1 (data _ (bracket r).1).1
  have width (r : α) : sides (guard r) ≤ 8*k^2 := calc
    _ ≤ 2*(sides (R r)+sides (L r))^2 :=
      slab_sides (data _ (bracket r).2.1).1 (data _ (bracket r).1).1
    _ ≤ 2*(k+k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add (data _ (bracket r).2.1).2.2 (data _ (bracket r).1).2.2) _)
    _ = _ := by ring
  obtain ⟨le,room⟩ := sampled_guard_bound hk hd
  have loss (r : α) : ∃ E : Finset ι, E.card ≤ K*d ∧
      ∀ i ∈ T, i ∉ E → respects (S i) (R r) ∧ Disjoint (points (S i)) (guard r) := by
    obtain ⟨l,u,_,gap⟩ := bracket r
    obtain ⟨E,a,lo⟩ := charges _ l
    obtain ⟨F,b,hi⟩ := charges _ u
    let H := T.filter fun i => ∃ p ∈ B i, p ∈ frontier (guard r)
    have count : H.card ≤ 2*sides (guard r) :=
      group_frontier_witness_count B (Finset.filter_subset _ _) apart (reg r)
        (fun _ h => (Finset.mem_filter.mp h).2)
    refine ⟨(E ∪ F) ∪ H,?_,?_⟩
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add a b))
        (count.trans (Nat.mul_le_mul_left 2 (width r)))).trans room)
    intro i h keep
    have outside : (i ∉ E ∧ i ∉ F) ∧ i ∉ H := by simpa only [Finset.mem_union,not_or] using keep
    refine ⟨hi i h outside.1.2,?_⟩
    by_contra bad
    obtain ⟨A,hA,hit⟩ := events i h
    exact outside.2 (Finset.mem_filter.mpr ⟨h,sampled_guard_crossing
      (data _ l).1 (data _ u).1 (gap A hA) (data _ hA).1 hit (boxes i h).2.1.isPreconnected
      (boxes i h).2.2.2 (lo i h outside.1.1) (hi i h outside.1.2) bad⟩)
  have parts (r : α) : IsRegion (R r) ∧ R r ⊆ P ∧ sides (R r) ≤ K ∧
      IsRegion (guard r) ∧ sides (guard r) ≤ K := by
    obtain ⟨shape,inP,bound⟩ := data _ (bracket r).2.1
    exact ⟨shape,inP,bound.trans le,reg r,(width r).trans (Nat.mul_le_mul_right _ (by decide))⟩
  obtain ⟨U,W,E,Y,quota,paid,num,inY,active,tree,keep⟩ := cuts_within_group rank R guard M
    sweep.shape (sweep.price.trans le) (hk.trans le) hG parts mono
    (fun p hp r h => (sidesOf p (marks p hp) r h).1)
    (fun p hp r h => (sidesOf p (marks p hp) r h).2) loss
  exact ⟨U.card,W,E,Y,quota,paid,num,inY,active,tree,
    fun i hi ok contained => keep i (Finset.mem_filter.mpr ⟨hi,contained⟩) ok contained⟩

end Lax610153Proofs
