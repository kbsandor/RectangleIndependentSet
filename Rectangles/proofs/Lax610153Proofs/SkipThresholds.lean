import Lax610153Proofs.DyadicHistory
import Lax610153Proofs.UpdateTheorem
import Lax610153Proofs.MixedRun
import Lax610153Proofs.MatePolicy

/-!
# Restarting at selected thresholds of a fixed geometry history
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Groups Lax610153.Spines Lax610153.Combs
open Lax610153.Extensions Lax610153.Rotate Lax610153.Predecessor Lax610153.Versions
open Lax610153.Levels Lax610153.StripSchedule Lax610153.Subdivision Lax610153.Update

variable {ι α : Type} [DecidableEq ι] [LinearOrder α]
variable {S : ι → Segment} {B : Cell} {g : Rules ι} {m s : ℕ}
variable {policy : Policy S B m s α}

/-- The threshold only lower-bounds the number of free teeth consumed by
an insertion. Changing it does not change the coordinate rules. -/
theorem step_threshold_mono {d e : ℕ} (le : e ≤ d) :
    Step S B g d ≤ Step S B g e := by
  intro q r step
  rcases step with ⟨l, u, y, valid, used, eq⟩ | ⟨l, u, y, valid, used, eq⟩
  · exact Or.inl ⟨l, u, y, valid, le.trans used, eq⟩
  · exact Or.inr ⟨l, u, y, valid, le.trans used, eq⟩

/-- A recorded drawing and marked spines, independent of its panel and pairing data. -/
structure FixedGeometry (S : ι → Segment) (B : Cell) where
  q : State ι
  rods : Set Rod
  marks : Set Rod
  recorded : Recorded S B q rods
  spines : SpinesOf rods marks

def fixedGeometry (h : Level S B m s) : FixedGeometry S B :=
  ⟨h.q, h.A.D, h.A.M, h.recorded, h.A.plan.spines⟩

omit [DecidableEq ι] in
private theorem fixed_geometry_eq {a b : FixedGeometry S B}
    (state : a.q = b.q) (rods : a.rods = b.rods) (marks : a.marks = b.marks) : a = b := by
  cases a
  cases b
  cases state
  cases rods
  cases marks
  rfl

/-- The data that persist when pairing updates at intermediate thresholds
are omitted. The final stopped predicate remains at the final threshold. -/
structure FixedAdvance (g : Rules ι) (a b : FixedGeometry S B) (d : ℕ) : Prop where
  path : Relation.ReflTransGen (Step S B g d) a.q b.q
  stop : Stopped S B g d b.q
  keeps : a.rods ⊆ b.rods
  marks : a.marks ⊆ b.marks
  free : b.q.free ⊆ a.q.free
  teeth : Rod.bar '' (b.rods \ b.marks) =
    Rod.bar '' (a.rods \ a.marks) ∪ S '' ((a.q.free : Set ι) \ (b.q.free : Set ι))

theorem fixed_advance {first last : Level S B m s} {d : ℕ}
    (move : Advance g policy first d last) :
    FixedAdvance g (fixedGeometry first) (fixedGeometry last) d :=
  ⟨move.path, move.stop, move.keeps, move.marks, (charge_level move).1, move.teeth⟩

/-- Lower the earlier threshold along the actual insertion path and
compose the endpoint assignments. The already consumed free indices
and the later consumed free indices are disjoint. -/
theorem fixed_advance_trans {first middle last : FixedGeometry S B} {d e : ℕ}
    (le : e ≤ d) (earlier : FixedAdvance g first middle d)
    (later : FixedAdvance g middle last e) : FixedAdvance g first last e := by
  refine ⟨((Relation.ReflTransGen.mono (step_threshold_mono le)) _ _ earlier.path).trans later.path,
    later.stop, earlier.keeps.trans later.keeps, earlier.marks.trans later.marks,
    later.free.trans earlier.free, ?_⟩
  rw [later.teeth, earlier.teeth, Set.union_assoc, ← Set.image_union]
  rw [Set.sdiff_union_sdiff_cancel earlier.free later.free]

/-- Collapse a nonempty interval of an existing threshold history to its
last threshold, keeping the actual states, drawings, and marked spines. -/
theorem regroup_threshold_history {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {d total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X (ds ++ [d]) last Y total visits)
    (lower : ∀ e ∈ ds, d ≤ e) : FixedAdvance g (fixedGeometry first) (fixedGeometry last) d := by
  induction ds generalizing first X total visits with
  | nil =>
    rw [List.nil_append] at hist
    cases hist with
    | cons _ move _ rest =>
      cases rest with
      | nil => exact fixed_advance move
  | cons e ds ih =>
    rw [List.cons_append] at hist
    cases hist with
    | cons _ move _ tail =>
      exact fixed_advance_trans (lower e List.mem_cons_self) (fixed_advance move)
        (ih tail fun e he => lower e (List.mem_cons_of_mem _ he))

/-- Restart at the prescribed drawing and marked spines, rebuilding the
panel source, interval transfer and pairing record. Only the incoming
level's pairing record is used. -/
theorem restart_fixed_advance (hm : 0 < m) (hs : 0 < s)
    {first : Level S B m s} {target : FixedGeometry S B} {d : ℕ} (hd : 0 < d)
    (move : FixedAdvance g (fixedGeometry first) target d) :
    ∃ last : Level S B m s, fixedGeometry last = target ∧ Advance g MateRound.neutralPolicy first d last := by
  by_cases nonempty : target.marks.Nonempty
  · obtain ⟨N, eqD, eqM⟩ :=
      layout_of_marked first.A.plan.size target.recorded.diagram target.spines nonempty
    have keepN : first.A.D ⊆ N.D := by rw [eqD]; exact move.keeps
    have marksN : first.A.M ⊆ N.M := by rw [eqM]; exact move.marks
    have nowN : Recorded S B target.q N.D := by rw [eqD]; exact target.recorded
    have teethN : Rod.bar '' (N.D \ N.M) =
        Rod.bar '' (first.A.D \ first.A.M) ∪ S '' ((first.q.free : Set ι) \ (target.q.free : Set ι)) := by
      rw [eqD, eqM]
      exact move.teeth
    obtain ⟨G, T, H, J, L, step⟩ :=
      geometric_transfer hd first.recorded keepN marksN nowN move.stop teethN
    have drawing := step.next.drawing.trans eqD
    have spines := step.next.marks.trans eqM
    have keepT : first.A.D ⊆ T.D := by rw [drawing]; exact move.keeps
    have marksT : first.A.M ⊆ T.M := by rw [spines]; exact move.marks
    have recorded : Recorded S B target.q T.D := by rw [drawing]; exact target.recorded
    have teethT : Rod.bar '' (T.D \ T.M) =
        Rod.bar '' (first.A.D \ first.A.M) ∪ S '' ((first.q.free : Set ι) \ (target.q.free : Set ι)) := by
      rw [drawing, spines]
      exact move.teeth
    obtain ⟨out, progress, chosen⟩ :=
      MateRound.choose_neutral_versions hm hs first.book first.recorded keepT marksT teethT step
    let last : Level S B m s := ⟨target.q, T, out, recorded, Or.inr (spines.symm ▸ nonempty)⟩
    exact ⟨last, fixed_geometry_eq rfl drawing spines,
      ⟨move.path, move.stop, keepT, marksT, teethT, Or.inr ⟨N, G, H, J, L, step, progress, chosen⟩⟩⟩
  · have noMarks : target.marks = ∅ := Set.not_nonempty_iff_eq_empty.mp nonempty
    have noRods : target.rods = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j, hj, _⟩ := target.spines.tooth i hi
      exact nonempty ⟨j, hj⟩
    have init := first.ready.resolve_right (fun old => nonempty (old.mono move.marks))
    have none : S '' ((first.q.free : Set ι) \ (target.q.free : Set ι)) = ∅ := by
      simpa [noRods, init.rods, fixedGeometry] using move.teeth.symm
    have keepFree : first.q.free ⊆ target.q.free := by
      intro i hi
      by_contra ni
      have hit : S i ∈ S '' ((first.q.free : Set ι) \ (target.q.free : Set ι)) :=
        Set.mem_image_of_mem _ ⟨hi, ni⟩
      exact (none ▸ hit).elim
    have free : first.q.free = target.q.free := Finset.Subset.antisymm keepFree move.free
    have comb1 : first.q.combs = ∅ := by
      simpa [init.rods, drawing] using first.recorded.exactUnion.symm
    have comb2 : target.q.combs = ∅ := by
      simpa [noRods, drawing] using target.recorded.exactUnion.symm
    have equal : first.q = target.q := congrArg₂ State.mk free (comb1.trans comb2.symm)
    exact ⟨first, fixed_geometry_eq equal (init.rods.trans noRods.symm) (init.marks.trans noMarks.symm),
      ⟨.refl, equal.symm ▸ move.stop, Set.Subset.rfl, Set.Subset.rfl, by simp, Or.inl ⟨rfl, init⟩⟩⟩

/-- A list of retained endpoints and the geometric transitions between them. -/
inductive FixedSchedule (g : Rules ι) : FixedGeometry S B → List (ℕ × FixedGeometry S B) → Prop
  | nil {first : FixedGeometry S B} : FixedSchedule g first []
  | cons {first next : FixedGeometry S B} {d : ℕ} {rest : List (ℕ × FixedGeometry S B)} :
      0 < d → FixedAdvance g first next d → FixedSchedule g next rest →
      FixedSchedule g first ((d, next) :: rest)

/-- Rebuild all pairing levels and actual strip sheets for a prescribed
geometric schedule. The resulting visits have exactly the input drawings
and spine sets, with newly constructed pairing and strip data. -/
theorem rebuild_fixed_history (hm : 0 < m) (hs : 2 ≤ s)
    (large : 1024 ≤ m) (square : s = m^2)
    {source : FixedGeometry S B} {stops : List (ℕ × FixedGeometry S B)}
    (schedule : FixedSchedule g source stops) :
    ∀ (first : Level S B m s) (X : Sheet m s), fixedGeometry first = source → presents first.book X →
      ∃ (last : Level S B m s) (Y : Sheet m s) (total : ℕ) (visits : List (Level S B m s × Sheet m s)),
        TrailHistory g MateRound.neutralPolicy first X (stops.map Prod.fst) last Y total visits ∧
          visits.map (fun p => fixedGeometry p.1) = source :: stops.map Prod.snd := by
  induction schedule with
  | nil =>
    intro first X eq ready
    exact ⟨first, X, 0, [(first, X)], .nil ready, by simp [eq]⟩
  | @cons source target d rest positive move _ ih =>
    intro first X eq ready
    have actual : FixedAdvance g (fixedGeometry first) target d := eq.symm ▸ move
    obtain ⟨next, geometry, advance⟩ :=
      restart_fixed_advance hm (by omega) positive actual
    obtain ⟨V, nextReady, follows⟩ := next_sheet hm hs large square advance ready
    obtain ⟨last, Y, total, visits, history, drawn⟩ := ih next V geometry nextReady
    exact ⟨last, Y, _, (first, X) :: visits, .cons ready advance follows history, by simp [eq, drawn]⟩


private theorem history_first_visit {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds last Y total visits) :
    visits[0]? = some (first, X) := by
  cases hist <;> rfl

private theorem history_last_visit {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds last Y total visits) :
    visits[ds.length]? = some (last, Y) := by
  induction hist with
  | nil => rfl
  | cons _ _ _ _ ih => simpa using ih

private theorem history_suffix_take {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds last Y total visits) (i : ℕ) (within : i ≤ ds.length) :
    ∃ (start : Level S B m s) (Z : Sheet m s) (remaining : ℕ),
      TrailHistory g policy start Z (ds.drop i) last Y remaining (visits.drop i) := by
  induction hist generalizing i with
  | nil ready =>
    have eq : i = 0 := by simpa using within
    subst i
    exact ⟨_, _, _, .nil ready⟩
  | cons ready advance follows _ ih =>
    cases i with
    | zero => exact ⟨_, _, _, .cons ready advance follows (by assumption)⟩
    | succ j =>
      simpa using ih j (Nat.le_of_succ_le_succ within)

private theorem history_prefix_take {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds last Y total visits) (n : ℕ) (within : n ≤ ds.length) :
    ∃ (stop : Level S B m s) (Z : Sheet m s) (used : ℕ),
      TrailHistory g policy first X (ds.take n) stop Z used (visits.take (n + 1)) := by
  induction hist generalizing n with
  | nil ready =>
    have eq : n = 0 := by simpa using within
    subst n
    exact ⟨_, _, _, .nil ready⟩
  | cons ready advance follows _ ih =>
    cases n with
    | zero => exact ⟨_, _, _, .nil ready⟩
    | succ j =>
      obtain ⟨stop, Z, used, part⟩ := ih j (Nat.le_of_succ_le_succ within)
      exact ⟨stop, Z, _, .cons ready advance follows part⟩

/-- A block between two actual visit ordinals can be regrouped without
rerunning the geometric insertion choices. -/
theorem regroup_history_between {first last : Level S B m s} {X Y : Sheet m s}
    {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ds last Y total visits) {i j d : ℕ}
    (order : i ≤ j) (bound : j ≤ ds.length)
    {a b : Level S B m s × Sheet m s} (left : visits[i]? = some a) (right : visits[j]? = some b)
    {skipped : List ℕ} (block : (ds.drop i).take (j - i) = skipped ++ [d])
    (lower : ∀ e ∈ skipped, d ≤ e) : FixedAdvance g (fixedGeometry a.1) (fixedGeometry b.1) d := by
  obtain ⟨start, V, remaining, suffix⟩ := history_suffix_take hist i (order.trans bound)
  have within : j - i ≤ (ds.drop i).length := by rw [List.length_drop]; omega
  obtain ⟨stop, W, used, part⟩ := history_prefix_take suffix (j - i) within
  have firstEq : (start, V) = a := by
    have eq := history_first_visit suffix
    rw [List.getElem?_drop, Nat.add_zero, left] at eq
    exact (Option.some.inj eq).symm
  have lastEq : (stop, W) = b := by
    have eq := history_last_visit part
    rw [List.length_take, Nat.min_eq_left within, List.getElem?_take_of_succ,
      List.getElem?_drop, Nat.add_sub_of_le order, right] at eq
    exact (Option.some.inj eq).symm
  rw [block] at part
  exact (congrArg Prod.fst firstEq) ▸ (congrArg Prod.fst lastEq) ▸ regroup_threshold_history part lower


/-- Any two retained dyadic visits bound one valid geometric restart.
The ordinal for the initial state is obtained by taking `higher = n`. -/
theorem regroup_dyadic_history_between {n total : ℕ} {first last : Level S B m s}
    {X Y : Sheet m s} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ((List.range n).reverse.map (fun j => 2^j))
      last Y total visits)
    {higher lower : ℕ} (inside : higher ≤ n) (order : lower < higher)
    {a b : Level S B m s × Sheet m s} (left : visits[n - higher]? = some a)
    (right : visits[n - lower]? = some b) :
    FixedAdvance g (fixedGeometry a.1) (fixedGeometry b.1) (2^lower) := by
  let ds := (List.range n).reverse.map (fun j => (2 : ℕ)^j)
  let i := n - higher
  let j := n - lower
  let k := j - i - 1
  have length : ds.length = n := by simp [ds]
  have isBefore : i < j := by dsimp [i, j]; omega
  have jLe : j ≤ ds.length := by rw [length]; dsimp [j]; omega
  have kBound : k < (ds.drop i).length := by rw [List.length_drop]; dsimp [k]; omega
  have indexing (t : ℕ) (ht : t < n) : ds[t]? = some (2^(n - 1 - t)) := by
    rw [List.getElem?_eq_getElem (by rwa [length])]
    simp [ds]
  have endPower : (ds.drop i)[k]? = some (2^lower) := by
    have idx : i + k < n := by dsimp [k, j]; omega
    have exponent : n - 1 - (i + k) = lower := by dsimp [k, j]; omega
    rw [List.getElem?_drop, indexing _ idx, exponent]
  let skipped := (ds.drop i).take k
  have block : (ds.drop i).take (j - i) = skipped ++ [2^lower] := by
    have width : j - i = k + 1 := by dsimp [k]; omega
    rw [width, List.take_succ_eq_append_getElem kBound, (List.getElem_eq_iff kBound).mpr endPower]
  refine regroup_history_between hist isBefore.le jLe left right block ?_
  intro e he
  obtain ⟨t, atT⟩ := List.mem_iff_getElem?.mp he
  have tBound : t < k := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atT
    have cap := List.length_take_le k (ds.drop i)
    exact bound.trans_le cap
  change ((ds.drop i).take k)[t]? = some e at atT
  rw [List.getElem?_take_of_lt tBound, List.getElem?_drop] at atT
  have index : i + t < n := by dsimp [k, j] at tBound; omega
  rw [indexing _ index] at atT
  rw [← Option.some.inj atT]
  apply Nat.pow_le_pow_right (by decide)
  dsimp [k, j] at tBound
  omega

/-- Build the geometric schedule from any decreasing list of exponents.
Each endpoint is read from its corresponding visit in the original history. -/
theorem dyadic_fixed_schedule {n total : ℕ} {first last : Level S B m s}
    {X Y : Sheet m s} {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy first X ((List.range n).reverse.map (fun j => 2^j))
      last Y total visits)
    (indices : List ℕ) (decreasing : indices.Pairwise (fun i j => j < i))
    (below : ∀ i ∈ indices, i < n) :
    FixedSchedule g (fixedGeometry first)
      (indices.map fun i => (2^i, fixedGeometry ((visits[n - i]?).getD (first, X)).1)) := by
  let retained (i : ℕ) := (2^i, fixedGeometry ((visits[n - i]?).getD (first, X)).1)
  have build (indices : List ℕ) (decreasing : indices.Pairwise (fun i j => j < i))
      (cursor : ℕ) (inside : cursor ≤ n) (below : ∀ i ∈ indices, i < cursor)
      (a : Level S B m s × Sheet m s) (actual : visits[n - cursor]? = some a) :
      FixedSchedule g (fixedGeometry a.1) (indices.map retained) := by
    induction indices generalizing cursor a with
    | nil => exact .nil
    | cons i rest ih =>
      obtain ⟨beforeRest, restDecreases⟩ := List.pairwise_cons.mp decreasing
      have before := below i List.mem_cons_self
      have inRange : i ≤ n := before.le.trans inside
      obtain ⟨b, atB, _⟩ := dyadic_history_visit hist inRange
      have move := regroup_dyadic_history_between hist inside before actual atB
      have tail := ih restDecreases i inRange beforeRest b atB
      have head : retained i = (2^i, fixedGeometry b.1) := by simp [retained, atB]
      rw [List.map_cons, head]
      exact .cons (pow_pos (by decide) _) move tail
  exact build indices decreasing n le_rfl below (first, X) (by simpa using history_first_visit hist)

end Lax610153Proofs
