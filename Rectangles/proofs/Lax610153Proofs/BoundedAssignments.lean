import Lax610153Proofs.Recording
import Lax610153.Groups

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions Lax610153.Rotate

variable {ι : Type} {S : ι → Segment} {q q' : State ι}
  {B : Box ℝ} {D M : Set Rod} {G : Choice} {d : ℕ} {g : Rules ι}

private theorem bounded_assignment_relax {H : Choice} {l r y : ℝ}
    (hx : G.xs ⊆ H.xs) (hy : G.ys ⊆ H.ys) (ht : G.tol = H.tol)
    (h : Admissible S q.free B q.combs H l r y) :
    Admissible S q.free B q.combs G l r y := by
  refine ⟨h.length_pos, h.inside, h.avoids, ?_, ?_, ?_, h.transverse, ?_, ?_⟩
  · exact fun he => h.support (he.imp_left fun hw => hy hw)
  · exact fun he => h.left (he.imp_left fun hw => hx hw)
  · exact fun he => h.right (he.imp_left fun hw => hx hw)
  · rw [ht]
    exact h.nearLeft
  · rw [ht]
    exact h.nearRight

private theorem bounded_assignment_batch {A : Finset ι} {n : ℕ} {l r y : ℝ} (lt : l < r)
    (fresh : ∀ i ∈ D, i.label ≠ n) (m : SpinesOf D M) :
    let c : Rod := ⟨n, spine l r y lt⟩
    let H := crossings S A l r y
    let F := D ∪ batch S H n c.bar
    SpinesOf F (insert c M) ∧
      F \ insert c M = (D \ M) ∪ (fun i => Rod.mk n (S i)) '' (H : Set ι) := by
  intro c H F
  have old_ne {i : Rod} (hi : i ∈ D) : i ≠ c :=
    fun eq => fresh i hi (congrArg Rod.label eq)
  have tooth_dir {i : ι} (hi : i ∈ H) : (S i).vertical ≠ c.bar.vertical := by
    change (S i).vertical ≠ false
    simp [(mem_crossings.mp hi).2.1]
  have marked : SpinesOf F (insert c M) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro i (eq | hi)
      · exact Or.inr (Or.inl eq)
      · exact Or.inl (m.sub hi)
    · rintro i (rfl | hi) j (rfl | hj) eq
      · rfl
      · exact (fresh j (m.sub hj) eq.symm).elim
      · exact (fresh i (m.sub hi) eq).elim
      · exact m.labels hi hj eq
    · rintro i (hi | hi)
      · obtain ⟨j, hj, hj'⟩ := m.tooth i hi
        exact ⟨j, Set.mem_insert_of_mem _ hj, hj'⟩
      refine ⟨c, Set.mem_insert _ _, ?_⟩
      rcases hi with rfl | ⟨j, hj, rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr (tooth_dir hj)⟩
  refine ⟨marked, ?_⟩
  ext i
  constructor
  · rintro ⟨hi | (rfl | hi), hm⟩
    · exact Or.inl ⟨hi, fun hj => hm (Set.mem_insert_of_mem _ hj)⟩
    · exact (hm (Set.mem_insert _ _)).elim
    · exact Or.inr hi
  · rintro (⟨hi, hm⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Or.inl hi, fun hj => (Set.mem_insert_iff.mp hj).elim (old_ne hi) hm⟩
    · refine ⟨Or.inr (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩), ?_⟩
      rintro (eq | eq)
      · exact tooth_dir hj (congrArg (fun r : Rod => r.bar.vertical) eq)
      · exact fresh _ (m.sub eq) rfl

variable [DecidableEq ι]

private theorem bounded_assignment_draw (h : Recorded S B q D) (m : SpinesOf D M)
    (hd : 0 < d) (move : Draw S B G d q q') :
    ∃ r F N, Draw S B G d q r ∧ D ⊆ F ∧ M ⊆ N ∧ Recorded S B r F ∧ SpinesOf F N ∧
      Rod.bar '' (F \ N) = Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι)) ∧
      N.ncard ≤ M.ncard + 1 := by
  obtain ⟨l, r, y, hs, count, rfl⟩ := move
  have hne := Finset.card_pos.mp (hd.trans_le count)
  have hc : Clear q.combs l r y := fun x hx =>
    Set.disjoint_left.mp hs.avoids (show (x, y) ∈ trace l r y from ⟨⟨hx.1.le, hx.2.le⟩, rfl⟩)
  obtain ⟨H, fresh, hx, hy, ht⟩ := reserve_coordinates h.diagram.finite G
  obtain ⟨a, b, c, _, _, _, _, ha, eq⟩ :=
    shorten_and_perturb h.valid.input h.valid.closed H hc hne H.pos
  obtain ⟨n, hn⟩ := (Set.infinite_univ (α := ℕ)).exists_notMem_finite
    (h.diagram.finite.image Rod.label)
  have hn' : ∀ i ∈ D, i.label ≠ n :=
    fun i hi e => hn.2 ⟨i, hi, e⟩
  let K := crossings S q.free a b c
  let axis : Rod := ⟨n, spine a b c ha.length_pos⟩
  have marked := bounded_assignment_batch (S := S) (A := q.free) (y := c) ha.length_pos hn' m
  have consumed : (q.free : Set ι) \ ((insertComb S q a b c).free : Set ι) = (K : Set ι) := by
    change (q.free : Set ι) \ ((q.free \ K : Finset ι) : Set ι) = (K : Set ι)
    rw [Finset.coe_sdiff, Set.sdiff_sdiff_cancel_left]
    exact fun _ hi => (mem_crossings.mp hi).1
  refine ⟨insertComb S q a b c, D ∪ batch S K n axis.bar, insert axis M,
    ⟨a, b, c, bounded_assignment_relax hx hy ht ha, by rwa [eq], rfl⟩,
    Set.subset_union_left, Set.subset_insert _ _, record_insert n hn' h fresh ha, marked.1, ?_, Set.ncard_insert_le axis M⟩
  rw [marked.2, Set.image_union, Set.image_image, consumed]

private theorem bounded_assignment_flipped_teeth (D M : Set Rod) :
    Rod.bar '' ((flipRod '' D) \ (flipRod '' M)) = turn '' (Rod.bar '' (D \ M)) := by
  rw [← Set.image_sdiff (Function.LeftInverse.injective flipRod_twice), Set.image_image,
    Set.image_image]
  rfl

private theorem bounded_assignment_step (h : Recorded S B q D) (m : SpinesOf D M)
    (hd : 0 < d) (move : Step S B g d q q') :
    ∃ r F N, Step S B g d q r ∧ D ⊆ F ∧ M ⊆ N ∧ Recorded S B r F ∧ SpinesOf F N ∧
      Rod.bar '' (F \ N) = Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι)) ∧
      N.ncard ≤ M.ncard + 1 := by
  rcases move with hor | ver
  · obtain ⟨r, F, N, draw, sub, msub, h', m', teeth, count⟩ := bounded_assignment_draw h m hd hor
    exact ⟨r, F, N, Or.inl draw, sub, msub, h', m', teeth, count⟩
  · obtain ⟨r, F, N, draw, sub, msub, h', m', teeth, count⟩ :=
      bounded_assignment_draw (recorded_flip h) (spines_flip m) hd ver
    have twice := recorded_flip h'
    have eq : turn ∘ (turn ∘ S) = S := funext fun _ => turn_twice _
    rw [eq] at twice
    refine ⟨flipState r, flipRod '' F, flipRod '' N, Or.inr ?_, ?_, ?_, twice, spines_flip m', ?_, ?_⟩
    · rw [flip_twice]
      exact draw
    · exact fun i hi => ⟨flipRod i, sub (Set.mem_image_of_mem _ hi), flipRod_twice i⟩
    · exact fun i hi => ⟨flipRod i, msub (Set.mem_image_of_mem _ hi), flipRod_twice i⟩
    · change Rod.bar '' ((flipRod '' F) \ (flipRod '' N)) =
        Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι))
      rw [bounded_assignment_flipped_teeth, teeth, Set.image_union, bounded_assignment_flipped_teeth]
      simp only [Set.image_image, Function.comp_apply, turn_twice]
      rfl
    · have inj := Function.LeftInverse.injective flipRod_twice
      rw [Set.ncard_image_of_injective N inj]
      simpa only [Set.ncard_image_of_injective M inj] using count

private theorem bounded_assignment_step_free (move : Step S B g d q q') :
    (q'.free : Set ι) ⊆ (q.free : Set ι) := by
  rcases move with ⟨l, r, y, _, _, rfl⟩ | ⟨l, r, y, _, _, eq⟩
  · exact Finset.sdiff_subset
  · intro i hi
    change i ∈ (flipState q').free at hi
    rw [eq] at hi
    exact (Finset.mem_sdiff.mp hi).1

private theorem bounded_assignment_path_free (path : Relation.ReflTransGen (Step S B g d) q q') :
    (q'.free : Set ι) ⊆ (q.free : Set ι) := by
  induction path with
  | refl => exact Set.Subset.rfl
  | tail _ step ih => exact (bounded_assignment_step_free step).trans ih

/-- Each inserted spine consumes at least one free index, so the total of
marked spines and free indices does not grow during threshold completion. -/
theorem bounded_assignments {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
    {B : Box ℝ} {D M : Set Rod} {d : ℕ} (g : Rules ι) (hd : 0 < d)
    (h : Recorded S B q D) (m : SpinesOf D M) :
    ∃ r F N, Relation.ReflTransGen (Step S B g d) q r ∧ D ⊆ F ∧ M ⊆ N ∧
      Recorded S B r F ∧ Stopped S B g d r ∧ SpinesOf F N ∧
      Rod.bar '' (F \ N) = Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι)) ∧
      N.ncard + r.free.card ≤ M.ncard + q.free.card := by
  by_cases stop : Stopped S B g d q
  · exact ⟨q, D, M, .refl, Set.Subset.rfl, Set.Subset.rfl, h, stop, m, by simp, le_rfl⟩
  unfold Stopped at stop
  push Not at stop
  obtain ⟨_, move⟩ := stop
  obtain ⟨r, F, N, step, dsub, msub, h', m', teeth, count⟩ := bounded_assignment_step h m hd move
  obtain ⟨t, T, U, path, dsub', msub', out, done, mark, teeth', budget⟩ :=
    bounded_assignments g hd (q := r) h' m'
  refine ⟨t, T, U, path.head step, dsub.trans dsub', msub.trans msub', out, done, mark, ?_, ?_⟩
  · rw [teeth', teeth, Set.union_assoc, ← Set.image_union,
      Set.sdiff_union_sdiff_cancel (bounded_assignment_step_free step) (bounded_assignment_path_free path)]
  · have consumed := step_decreases step
    omega
termination_by q.free.card
decreasing_by
  have := step_decreases step
  omega

end Lax610153Proofs
