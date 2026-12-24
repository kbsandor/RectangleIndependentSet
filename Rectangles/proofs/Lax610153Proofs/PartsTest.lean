import Lax610153.CyclicStrip
import Lax610153Proofs.BlockRemainder
import Lax610153Proofs.ClockBand
import Lax610153Proofs.ReturnBlocks

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges Lax610153.Transfer
open Lax610153.Subdivision Lax610153.Predecessor Lax610153.Refinement Lax610153.Walks
open Lax610153.Returns Lax610153.ItineraryWindows Lax610153.PositionTests Lax610153.CyclicStrip

variable {s : ℕ}

/-- Index a test by the row and old panel on which it is met. -/
def strip_hits (C : Cycle s) (U : Set (Set Cell)) (partition : Set Cell → Set (Set ℝ)) :
    Set (Fin C.len × Set Cell × Set ℝ) :=
  {p | p.2.1 ∈ U ∧ p.2.2 ∈ partition p.2.1 ∧
    ∃ x ∈ C.base, (C.row p.1 x).1.1 = p.2.1 ∧ time (C.row p.1 x) ∈ p.2.2}

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {J : Link → Set ℝ} {R V : Ranges} {partition : Set Cell → Set (Set ℝ)}
variable {C : Cycle s}

theorem strip_tests (reg : Regular C) (t : TestPartition G J R V partition)
    (rows : ∀ x ∈ C.base, ∀ i < C.len, (C.row i x).1.1 ∈ A.U ∧
      time (C.row i x) ∈ Set.Icc (R.lo (C.row i x).1.1) (R.hi (C.row i x).1.1)) :
    ∃ tests : Set (Set ℝ), tests.Finite ∧ tests.ncard ≤ (strip_hits C A.U partition).ncard ∧
      (∀ W ∈ tests, W.OrdConnected) ∧
      ∀ x ∈ C.base, ∀ y ∈ C.base, (∀ W ∈ tests, time x ∈ W ↔ time y ∈ W) →
        ∀ i < C.len,
          (∃ W ∈ partition (C.row i x).1.1, time (C.row i x) ∈ W ∧ time (C.row i y) ∈ W) ∧
          (together (change G J R V) (C.row i x).1 ↔ together (change G J R V) (C.row i y).1) := by
  classical
  choose clock isClock reads using fun i : Fin C.len => (reg.maps i i.isLt).read
  let allTests : Set (Fin C.len × Set Cell × Set ℝ) :=
    Set.univ ×ˢ {p : Set Cell × Set ℝ | p.1 ∈ A.U ∧ p.2 ∈ partition p.1}
  let pull (p : Fin C.len × Set Cell × Set ℝ) := clock p.1 ⁻¹' p.2.2
  have allFinite : allTests.Finite := Set.finite_univ.prod t.finite
  have hitsFinite := allFinite.subset (show strip_hits C A.U partition ⊆ allTests from
    fun p hp => ⟨Set.mem_univ p.1, hp.1, hp.2.1⟩)
  refine ⟨pull '' strip_hits C A.U partition, hitsFinite.image _, Set.ncard_image_le hitsFinite, ?_, ?_⟩
  · rintro W ⟨p, hp, rfl⟩
    have connected := (t.each p.2.1 hp.1 p.2.2 hp.2.1).2
    rcases (isClock p.1).mono with inc | dec
    · exact connected.preimage_mono inc.monotone
    · exact connected.preimage_anti dec.antitone
  · intro x hx y hy stable i hi
    have xValid := rows x hx i hi
    have inUnion : time (C.row i x) ∈ ⋃₀ partition (C.row i x).1.1 := by
      rw [t.cover _ xValid.1]
      exact xValid.2
    obtain ⟨W, hW, xW⟩ := Set.mem_sUnion.mp inUnion
    let ix : Fin C.len := ⟨i, hi⟩
    let key : Fin C.len × Set Cell × Set ℝ := (ix, (C.row i x).1.1, W)
    have keyHit : key ∈ strip_hits C A.U partition := ⟨xValid.1, hW, x, hx, rfl, xW⟩
    have xTest : time x ∈ pull key := by
      change clock ix (time x) ∈ W
      rw [← reads ix x hx]
      exact xW
    have yW := (stable (pull key) (Set.mem_image_of_mem pull keyHit)).mp xTest
    change clock ix (time y) ∈ W at yW
    rw [← reads ix y hy] at yW
    refine ⟨⟨W, hW, xW, yW⟩, ?_⟩
    have same := (reg.maps i hi).fixed x hx y hy
    have yPos : (C.row i y).1 = ((C.row i x).1.1, time (C.row i y)) :=
      Prod.ext same.1.symm rfl
    rw [yPos]
    exact t.same _ xValid.1 W hW _ xW _ yW

/-- Isolate each block cut by a test and use constant tests on the remaining
pieces. The original cyclic strip already consists of whole blocks. -/
theorem parts_test (reg : Regular C) (t : TestPartition G J R V partition)
    (rows : ∀ x ∈ C.base, ∀ i < C.len, (C.row i x).1.1 ∈ A.U ∧
      time (C.row i x) ∈ Set.Icc (R.lo (C.row i x).1.1) (R.hi (C.row i x).1.1)) :
    ∃ Parts : Set (Set ℝ), Parts.Finite ∧
      Parts.ncard ≤ 6 * (strip_hits C A.U partition).ncard + 1 ∧
      Parts.PairwiseDisjoint id ∧ ⋃₀ Parts = time '' C.base ∧
      ∀ W ∈ Parts, wholePart C W ∧
        ((∃ z ∈ time '' C.base, C.h z ≠ z ∧ W = block C.h C.num s C.shift z) ∨
          ((∀ x ∈ part C W, ∀ y ∈ part C W, ∀ i < C.len,
            ∃ Q ∈ partition (C.row i x).1.1, time (C.row i x) ∈ Q ∧ time (C.row i y) ∈ Q) ∧
            (intact C W (change G J R V) ∨
              ∃ i < C.len, ∀ x ∈ part C W, ¬together (change G J R V) (C.row i x).1))) := by
  classical
  obtain ⟨tests, testsFinite, testsCount, testsOrder, testsStable⟩ := strip_tests reg t rows
  let I := time '' C.base
  let ownBlock := block C.h C.num s C.shift
  let blocks := ownBlock '' I
  have cover : ⋃₀ blocks = I := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      exact reg.blocks z hz hx
    · intro hx
      exact Set.mem_sUnion.mpr ⟨ownBlock x, ⟨x, hx, rfl⟩, (block_partition_at C.shift x).1⟩
  have apart : blocks.PairwiseDisjoint id := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ different
    apply Set.disjoint_left.mpr
    intro z hx hy
    exact different (((block_partition_at C.shift x).2 z hx).trans
      ((block_partition_at C.shift y).2 z hy).symm)
  have intervals : ∀ b ∈ blocks, b.Nonempty ∧ b.OrdConnected := by
    rintro _ ⟨z, _, rfl⟩
    exact ⟨⟨z, (block_partition_at C.shift z).1⟩,
      block_interval reg.numbering (Nat.zero_lt_of_lt C.shift.isLt) C.shift z⟩
  obtain ⟨Parts, finite, count, order, disj, union, containsBlock, classify⟩ :=
    block_remainder (time_band reg.band) cover apart intervals testsFinite testsOrder
  refine ⟨Parts, finite, count.trans ?_, disj, union, ?_⟩
  · omega
  · intro W hW
    have leI : W ⊆ I := by
      intro x hx
      change x ∈ time '' C.base
      rw [← union]
      exact Set.mem_sUnion.mpr ⟨W, hW, hx⟩
    have blockWithin : ∀ z ∈ W, ownBlock z ⊆ W := by
      intro z hz
      obtain ⟨W', hW', contain⟩ := containsBlock (ownBlock z) ⟨z, leI hz, rfl⟩
      by_cases eq : W = W'
      · exact eq ▸ contain
      · exact (Set.disjoint_left.mp (disj hW hW' eq) hz
          (contain (block_partition_at C.shift z).1)).elim
    refine ⟨⟨(order W hW).1, (order W hW).2, leI, blockWithin⟩, ?_⟩
    rcases classify W hW with ⟨⟨z, hz, eq⟩, Q, _, x, hx, xQ, y, hy, yQ⟩ | stable
    · left
      have moves : C.h z ≠ z := by
        intro fixed
        rw [← eq] at hx hy
        change x ∈ block C.h C.num s C.shift z at hx
        change y ∈ block C.h C.num s C.shift z at hy
        rw [block, if_pos fixed] at hx hy
        have xy := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
        exact yQ (xy ▸ xQ)
      exact ⟨z, hz, moves, eq.symm⟩
    · right
      have rowStable (x : Tick) (hx : x ∈ part C W) (y : Tick) (hy : y ∈ part C W)
          (i : ℕ) (hi : i < C.len) :=
        testsStable x hx.1 y hy.1 (fun Q hQ => by
          rcases stable Q hQ with incl | hDisj
          · exact iff_of_true (incl hx.2) (incl hy.2)
          · exact iff_of_false (Set.disjoint_left.mp hDisj hx.2)
              (Set.disjoint_left.mp hDisj hy.2)) i hi
      refine ⟨fun x hx y hy i hi => (rowStable x hx y hy i hi).1, ?_⟩
      by_cases good : intact C W (change G J R V)
      · exact Or.inl good
      · right
        simp only [intact, not_forall] at good
        obtain ⟨i, hi, x, hx, xBad⟩ := good
        exact ⟨i, hi, fun y hy yGood => xBad ((rowStable x hx y hy i hi).2.mpr yGood)⟩

end Lax610153Proofs
