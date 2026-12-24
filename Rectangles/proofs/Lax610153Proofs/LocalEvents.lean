import Lax610153Proofs.WholeRows
import Lax610153Proofs.RowNeighborhood
import Lax610153Proofs.CycleNeighborhood
import Lax610153Proofs.SweepCover

namespace Lax610153Proofs

open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.TimeRanges Lax610153.Bands Lax610153.BandRegions
open Lax610153.ItineraryWindows Lax610153.Orientation
open Lax610153.Strips Lax610153.CyclicStrip Lax610153.StripSchedule
open Lax610153.WholeStrips Lax610153.StripPrefixes Lax610153.PrefixOrder

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
variable {X : Sheet m s} {v : Fin m} {i : Index s}

private theorem reading_from_rows (h : presents r X) (hi : i ∈ members X v)
    {I : Set Tick} {f : ℕ → Tick → Tick} {entered : ℝ → ℝ → Prop}
    (band : Band I) (image : ∀ j < rows i, atRow i j = f j '' I)
    (maps : ∀ j < rows i, LocalMap I (f j))
    (unique : ∀ j < rows i, ∀ k < rows i, ∀ x ∈ I, ∀ y ∈ I,
      (f j x).1 = (f k y).1 → x = y)
    (reading : ∀ z a, readAt i z a ↔
      ∃ x ∈ I, entered z (time x) ∧ ∃ j < rows i, (f j x).1 = a.1)
    (localOrder : ∃ F : Set ℝ, F.Countable ∧ ∀ z ∉ F, ∃ l u : ℝ,
      z ∈ Set.Ioo l u ∧ ∀ y ∈ Set.Ioo l u, entered z y ↔ y ≤ z) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ a, whole i a → time a ∉ E →
      ∃ z l u, time a ∈ Set.Ioo l u ∧
        (∀ t ∈ Set.Ioo l u, whole i ((a.1.1, t), true)) ∧
        ((∀ t ∈ Set.Ioo l u, readAt i z ((a.1.1, t), true) ↔ t ≤ time a) ∨
          (∀ t ∈ Set.Ioo l u, readAt i z ((a.1.1, t), true) ↔ time a ≤ t)) := by
  classical
  obtain ⟨F, countF, order⟩ := localOrder
  have clockAt (j : Fin (rows i)) := (maps j j.isLt).read
  choose c clock read using clockAt
  let bad (j : Fin (rows i)) : Set ℝ :=
    {lower (atRow i j), upper (atRow i j)} ∪ c j '' F
  let E := ⋃ j, bad j
  have count : E.Countable := Set.countable_iUnion fun j =>
    ((Set.countable_singleton _).insert _).union (countF.image _)
  refine ⟨E, count, ?_⟩
  rintro a ⟨j, hj, q, hq, ea⟩ outside
  rw [image j hj] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  let k : Fin (rows i) := ⟨j, hj⟩
  have timeAt : time (f j x) = time a := congrArg Prod.snd ea
  have away : time (f j x) ∉ bad k := by
    rw [timeAt]
    exact fun hit => outside (Set.mem_iUnion.mpr ⟨k, hit⟩)
  have sourceAway : time x ∉ F := fun hit =>
    away (Or.inr ⟨time x, hit, (read k x hx).symm⟩)
  have notEnd : time (f j x) ∉ ({lower (atRow i j), upper (atRow i j)} : Set ℝ) :=
    fun hit => away (Or.inl hit)
  have sub := ((row_data h hi).2 j hj).2
  have rowBand := ((row_data h hi).2 j hj).1
  obtain ⟨_, _, bounds, _⟩ := band_bounds r rowBand sub
  have fMem : f j x ∈ atRow i j := (image j hj).symm ▸ Set.mem_image_of_mem _ hx
  have bounded := (bounds (f j x) fMem).2
  have insideRow : time (f j x) ∈ Set.Ioo (lower (atRow i j)) (upper (atRow i j)) := by
    refine ⟨lt_of_le_of_ne bounded.1 ?_, lt_of_le_of_ne bounded.2 ?_⟩
    · exact fun eq => notEnd (by simp [eq])
    · exact fun eq => notEnd (by simp [eq])
  obtain ⟨l, u, sourceInside, scan⟩ := order (time x) sourceAway
  rw [image j hj] at insideRow sub
  obtain ⟨inc, a₀, b₀, middle, lifts⟩ :=
    row_neighborhood r band (maps j hj) sub hx insideRow sourceInside
  have nearby (t : ℝ) (ht : t ∈ Set.Ioo a₀ b₀) :
      whole i ((a.1.1, t), true) ∧
        (readAt i (time x) ((a.1.1, t), true) ↔
          if inc then t ≤ time a else time a ≤ t) := by
    obtain ⟨y, hy, yInside, yTime, yCopy, yOrder⟩ := lifts t ht
    have host : (f j x).1.1 = a.1.1 := congrArg Prod.fst ea
    have yPos : (f j y).1 = (a.1.1, t) := Prod.ext (yCopy.1.trans host) yTime
    have mem : f j y ∈ atRow i j := (image j hj).symm ▸ Set.mem_image_of_mem _ hy
    refine ⟨⟨j, hj, f j y, mem, yPos⟩, ?_⟩
    rw [reading, ← timeAt, ← yOrder, ← scan (time y) yInside]
    constructor
    · rintro ⟨w, hw, prior, p, hp, wPos⟩
      have eq := unique p hp j hj w hw y hy (wPos.trans yPos.symm)
      exact eq ▸ prior
    · exact fun prior => ⟨y, hy, prior, j, hj, yPos⟩
  refine ⟨time x, a₀, b₀, timeAt ▸ middle, fun t ht => (nearby t ht).1, ?_⟩
  cases inc
  · exact Or.inr (fun t ht => (nearby t ht).2)
  · exact Or.inl (fun t ht => (nearby t ht).2)

/-- Outside countably many row times, the whole strip has a local
neighborhood in the panel where a prefix is a single closed half-line. -/
theorem local_reading (h : presents r X) (hi : i ∈ members X v) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ a, whole i a → time a ∉ E →
      ∃ z l u, time a ∈ Set.Ioo l u ∧
        (∀ t ∈ Set.Ioo l u, whole i ((a.1.1, t), true)) ∧
        ((∀ t ∈ Set.Ioo l u, readAt i z ((a.1.1, t), true) ↔ t ≤ time a) ∨
          (∀ t ∈ Set.Ioo l u, readAt i z ((a.1.1, t), true) ↔ time a ≤ t)) := by
  rcases hi with ⟨p, hp, rfl⟩ | ⟨d, hd, rfl⟩
  · have til := h.2 v
    have path := til.valid p hp
    have baseImage : row p 0 = p.start := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        change p.route x 0 ∈ p.start
        rwa [path.beginAt x hx]
      · exact fun hq => ⟨q, hq, path.beginAt q hq⟩
    have startBand : Band p.start := baseImage ▸ path.interval 0 (Nat.zero_le _)
    have localMap (j : ℕ) (hj : j ≤ p.len) : LocalMap p.start (fun x => p.route x j) :=
      ⟨fun x hx y hy => (path.interval j hj).fixed _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩,
        path.transport j hj⟩
    refine reading_from_rows h (Or.inl ⟨p, hp, rfl⟩) (f := fun j x => p.route x j)
      (entered := fun z y => y ≤ z) startBand (fun _ _ => rfl)
      (fun j hj => localMap j (Nat.le_of_lt_succ hj)) ?_ ?_ ?_
    · intro j hj k hk x hx y hy eq
      have jle := Nat.le_of_lt_succ hj
      have kle := Nat.le_of_lt_succ hk
      have rowMem : p.route x j ∈ row p j := ⟨x, hx, rfl⟩
      obtain ⟨_, _, sameRow⟩ := til.rows (p.route x j) (til.inside p hp j jle rowMem)
      have index := (sameRow (p,j) ⟨⟨hp,jle⟩,x,hx,rfl⟩).trans
        (sameRow (p,k) ⟨⟨hp,kle⟩,y,hy,eq.symm⟩).symm
      have jk : j = k := congrArg Prod.snd index
      subst k
      obtain ⟨c, clock, read⟩ := path.transport j jle
      have timeEq : time (p.route x j) = time (p.route y j) := congrArg Prod.snd eq
      rw [read x hx, read y hy] at timeEq
      have same := startBand.fixed x hx y hy
      exact Prod.ext (Prod.ext same.1 (clock.bij.1 timeEq)) same.2
    · intro z a
      constructor
      · rintro ⟨x, hx, earlier, j, hj, eq⟩
        exact ⟨x, hx, earlier, j, Nat.lt_succ_of_le hj, eq⟩
      · rintro ⟨x, hx, earlier, j, hj, eq⟩
        exact ⟨x, hx, earlier, j, Nat.le_of_lt_succ hj, eq⟩
    · exact ⟨∅, Set.countable_empty, fun z _ =>
        ⟨z - 1, z + 1, ⟨by linarith, by linarith⟩, fun _ _ => Iff.rfl⟩⟩
  · have regular := (h.1.1 v).cycles.regular d hd
    refine reading_from_rows h (Or.inr ⟨d, hd, rfl⟩) (f := d.row)
      (entered := fun z y => y ∈ upto d z) regular.band (fun _ _ => rfl) regular.maps
      (fun j hj k hk x hx y hy eq => (regular.unique j hj k hk x hx y hy eq).2)
      ?_ (cycle_neighborhood regular)
    intro z a
    constructor
    · rintro ⟨x, ⟨hx, prior⟩, j, hj, eq⟩
      exact ⟨x, hx, prior, j, hj, eq⟩
    · rintro ⟨x, hx, prior, j, hj, eq⟩
      exact ⟨x, ⟨hx, prior⟩, j, hj, eq⟩

end Lax610153Proofs
