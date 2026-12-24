import Lax610153.GroupSweep
import Lax610153Proofs.MarkSelection
import Lax610153Proofs.SlabTree
import Lax610153Proofs.CornerSupport
import Mathlib.Order.Preorder.Chain

/-!
# Cutting a swept group at selected marks
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups
open Lax610153.Spines Lax610153.SweepCharges Lax610153.SegmentTrees Lax610153.GroupSweep
open scoped Classical

theorem group_empty_region : IsRegion (∅ : Region) :=
  ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem group_empty_sides : sides (∅ : Region) = 0 := by
  have empty : corners (∅ : Region) = ∅ := by
    ext z
    have none (r u : Bool) : ¬quadrant (∅ : Region) z.1 r u := by
      rintro ⟨δ, positive, all⟩
      have h : δ / 2 ∈ Set.Ioo 0 δ := ⟨by linarith, by linarith⟩
      exact all _ h _ h
    simp [corners, none]
  simp [sides, empty]

theorem group_peeling_width {U W : Finset Region} {P : Region} {k : ℕ}
    (hk : 1 ≤ k) (tree : SlabPeeling U P W) (host : sides P ≤ k)
    (cuts : ∀ R ∈ U, sides R ≤ k) :
    SlabPeeling.Bounded U k tree := by
  have square : k ≤ k^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ hk
  induction tree with
  | leaf P reg =>
    exact .leaf (host := reg) (host.trans (square.trans (Nat.le_mul_of_pos_left _ (by decide))))
  | @split P R W hR reg region sub next ih =>
    have small := cuts R hR
    have rem : sides (closure (P \ R)) ≤ 8*k^2 := by
      calc
        _ ≤ 2*(sides P + sides R)^2 := slab_sides reg region
        _ ≤ 2*(k+k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add host small) 2)
        _ = 8*k^2 := by ring
    have total : sides P + sides R + sides (closure (P \ R)) ≤ 192*k^2 := by
      calc
        _ ≤ k^2 + k^2 + 8*k^2 :=
          Nat.add_le_add (Nat.add_le_add (host.trans square) (small.trans square)) rem
        _ = 10*k^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    exact .split (cut := hR) (host := reg) (part := region) (sub := sub) total (rem.trans (Nat.mul_le_mul_right _ (by decide))) (ih small)

/-- The closed slab contains the interior points of its outer endpoint
that strictly miss the inner endpoint. A point on neither frontier
cannot lie in the boundary of the slab. -/
theorem group_open_slab {R T : Region} (regR : IsRegion R) (regT : IsRegion T)
    {p : Point} (atR : p ∈ interior R ∨ p ∉ R) (atT : p ∈ interior T ∨ p ∉ T)
    (hit : p ∈ closure (R \ T)) : p ∈ interior (closure (R \ T)) := by
  have inR := closure_minimal Set.sdiff_subset (region_isClosed regR) hit
  have avoid : Disjoint (R \ T) (interior T) :=
    Set.disjoint_sdiff_left.mono_right interior_subset
  have outT : p ∉ T :=
    atT.resolve_left (Set.disjoint_left.mp (avoid.closure_left isOpen_interior) hit)
  have included : interior R ∩ Tᶜ ⊆ closure (R \ T) :=
    fun _ h => subset_closure ⟨interior_subset h.1, h.2⟩
  exact (interior_maximal included (isOpen_interior.inter (region_isClosed regT).isOpen_compl))
    ⟨atR.resolve_right fun out => out inR, outT⟩

/-- Prefixes chosen from finite mark events yield a bounded dissection.
Each selected prefix is charged once. The event for a mark must lie
on an actual prefix frontier, which also handles ties there. -/
theorem group_division_at_events {ι : Type} {S : ι → Segment}
    {V : Finset ι} {k d G : ℕ} {P : Region} {U : Set Region}
    (host : IsRegion P) (hostSides : sides P ≤ k) (hk : 1 ≤ k) (hG : 1 ≤ G)
    (data : ∀ R ∈ U, IsRegion R ∧ R ⊆ P ∧ sides R ≤ k)
    (nested : ∀ R ∈ U, ∀ T ∈ U, R ⊆ T ∨ T ⊆ R)
    (loss : ∀ R ∈ U, ∃ E : Finset ι, E.card ≤ k*d ∧
      ∀ i ∈ V, i ∉ E → respects (S i) R)
    (M : Finset Point) (fronts : ∀ p ∈ M, ∃ R ∈ U, p ∈ frontier R) :
    ∃ (u : ℕ) (W : Finset Region) (E : Finset ι),
      G*u ≤ M.card ∧ E.card ≤ k*d*u ∧ W.card ≤ u+1 ∧
      (⋃ T ∈ W, T) = P ∧ (W : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ W, IsRegion T ∧ sides T ≤ 8*k^2 ∧
        (M.filter (· ∈ interior T)).card < G) ∧
      RegionTree (192*k^2) P (W : Set Region) ∧
      (∀ i ∈ V, i ∉ E → points (S i) ⊆ interior P →
        ∃ T ∈ W, points (S i) ⊆ interior T) := by
  classical
  let R := insert ∅ U
  have chain : IsChain (· ≤ ·) R := by
    intro A hA B hB _
    rcases Set.mem_insert_iff.mp hA with rfl | hA
    · exact Or.inl (Set.empty_subset _)
    rcases Set.mem_insert_iff.mp hB with rfl | hB
    · exact Or.inr (Set.empty_subset _)
    exact nested _ hA _ hB
  let : LinearOrder R := chain.linearOrder
  let : Nonempty R := ⟨⟨∅, Set.mem_insert _ _⟩⟩
  have reaches (p : Point) (hp : p ∈ M) :
      ∃ A : R, A.val ∈ U ∧ p ∈ frontier A.val := by
    obtain ⟨A, hA, atA⟩ := fronts p hp
    exact ⟨⟨A, Set.mem_insert_of_mem _ hA⟩, hA, atA⟩
  choose! event atEvent using reaches
  obtain ⟨choices, support, affordable, gap⟩ := mark_selection_separated M event (G := G) hG
  let cuts := choices.image (fun A : R => A.val)
  have chosen {A : Region} (hA : A ∈ cuts) : A ∈ U := by
    obtain ⟨r, here, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨p, hp, eq⟩ := support r here
    rw [← eq]
    exact (atEvent p hp).1
  have cutRegion (A : Region) (hA : A ∈ cuts) := (data A (chosen hA)).1
  have cutSub (A : Region) (hA : A ∈ cuts) := (data A (chosen hA)).2.1
  have cutSides (A : Region) (hA : A ∈ cuts) := (data A (chosen hA)).2.2
  obtain ⟨W, count, pieces, apart, cover, positions, tree⟩ :=
    slab_chain_peeling cuts host cutRegion cutSub
      (fun A hA B hB => nested A (chosen hA) B (chosen hB))
  have endData {A : Region} (hA : A ∈ insert ∅ (insert P cuts)) :
      IsRegion A ∧ sides A ≤ k := by
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨group_empty_region, by simp [group_empty_sides]⟩
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨host, hostSides⟩
    · exact ⟨cutRegion A hA, cutSides A hA⟩
  choose! bad boundBad using fun A hA => loss A (chosen hA)
  let E := cuts.biUnion bad
  have costE : E.card ≤ k*d*cuts.card := by
    simpa only [Nat.mul_comm cuts.card] using
      Finset.card_biUnion_le_card_mul cuts bad (k*d) (fun A hA => (boundBad A hA).1)
  refine ⟨cuts.card, W, E, (Nat.mul_le_mul_left _ Finset.card_image_le).trans affordable,
    costE, count, cover, apart, ?_, slab_tree (group_peeling_width hk tree hostSides cutSides), ?_⟩
  · intro T hT
    obtain ⟨reg, A, hA, B, hB, _, eq⟩ := pieces T hT
    have width : sides T ≤ 8*k^2 := by
      rw [eq]
      calc
        _ ≤ 2*(sides A + sides B)^2 := slab_sides (endData hA).1 (endData hB).1
        _ ≤ 2*(k+k)^2 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.add_le_add (endData hA).2 (endData hB).2) 2)
        _ = 8*k^2 := by ring
    refine ⟨reg, width, gap _ (Finset.filter_subset _ _) ?_⟩
    intro u hu
    have cu : u.val ∈ cuts := Finset.mem_image_of_mem _ hu
    rcases positions T hT u.val cu with inside | outside
    · left
      intro p hp
      apply lt_of_not_ge
      intro le
      have inc : u.val ⊆ (event p).val := le
      obtain ⟨inM, inner⟩ := Finset.mem_filter.mp hp
      exact (atEvent p inM).2.2 (interior_mono inc (inside inner))
    · right
      intro p hp
      apply lt_of_not_ge
      intro le
      have inc : (event p).val ⊆ u.val := le
      obtain ⟨inM, inner⟩ := Finset.mem_filter.mp hp
      have atFront := atEvent p inM
      have inEvent : p ∈ (event p).val :=
        (region_isClosed (data _ atFront.1).1).frontier_subset atFront.2
      exact Set.disjoint_left.mp outside inner (inc inEvent)
  · intro i hV safe inside
    have respectsCut (A : Region) (hA : A ∈ cuts) : respects (S i) A :=
      (boundBad A hA).2 i hV (fun badA => safe (Finset.mem_biUnion.mpr ⟨A, hA, badA⟩))
    have pointTile (p : Point) (hp : p ∈ points (S i)) : ∃ T ∈ W, p ∈ interior T := by
      have inUnion : p ∈ ⋃ T ∈ W, T := cover.symm ▸ interior_subset (inside hp)
      obtain ⟨T, hT, inT⟩ := Set.mem_iUnion₂.mp inUnion
      obtain ⟨_, A, hA, B, hB, _, eq⟩ := pieces T hT
      have atEnd {A : Region} (hA : A ∈ insert ∅ (insert P cuts)) :
          p ∈ interior A ∨ p ∉ A := by
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Or.inr (Set.notMem_empty p)
        rcases Finset.mem_insert.mp hA with rfl | hA
        · exact Or.inl (inside hp)
        rcases respectsCut A hA with inCut | outCut
        · exact Or.inl (inCut hp)
        · exact Or.inr (Set.disjoint_left.mp outCut hp)
      rw [eq] at inT
      exact ⟨T, hT, eq.symm ▸ group_open_slab (endData hA).1 (endData hB).1
        (atEnd hA) (atEnd hB) inT⟩
    obtain ⟨T, dataT, _⟩ := connected_tile (segment_connected (S i)) (segment_nonempty (S i))
      apart pointTile
    exact ⟨T, dataT.1, dataT.2⟩

/-- The geometric sweep supplies prefix-frontier events for generic marks. -/
theorem group_division {ι : Type} {S : ι → Segment} {V : Finset ι} {k d G : ℕ} {P : Region}
    (sweep : Swept S V k d P) (hk : 1 ≤ k) (hG : 1 ≤ G) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ M : Finset Point,
      (∀ p ∈ M, p ∈ interior P ∧ p.1 ∉ Z ∧ p.2 ∉ Z) →
      ∃ (u : ℕ) (W : Finset Region) (E : Finset ι),
        G*u ≤ M.card ∧ E.card ≤ k*d*u ∧ W.card ≤ u+1 ∧
        (⋃ T ∈ W, T) = P ∧ (W : Set Region).PairwiseDisjoint interior ∧
        (∀ T ∈ W, IsRegion T ∧ sides T ≤ 8*k^2 ∧
          (M.filter (· ∈ interior T)).card < G) ∧
        RegionTree (192*k^2) P (W : Set Region) ∧
        (∀ i ∈ V, i ∉ E → points (S i) ⊆ interior P →
          ∃ T ∈ W, points (S i) ⊆ interior T) := by
  obtain ⟨U, data, nested, ⟨Z, countable, fronts⟩, loss⟩ := sweep.sweep
  refine ⟨Z, countable, fun M valid =>
    group_division_at_events sweep.shape sweep.price hk hG data nested loss M ?_⟩
  intro p hp
  obtain ⟨inside, goodX, goodY⟩ := valid p hp
  exact fronts p inside goodX goodY

end Lax610153Proofs
