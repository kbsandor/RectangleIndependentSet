import Lax610153Proofs.PathLengths
import Lax610153Proofs.RowOverlay
import Lax610153Proofs.IndexTies

open scoped BigOperators Classical

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.Bands Lax610153.Strips Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Availability Lax610153.Orientation Lax610153.Paths

variable {m : ℕ} {F E : Lax610153.Walks.System} {U V : Systems m}
variable {X : ListOfWalks m} {p : Scores m} {w : Tick → Fin m} {v : Fin m}

/-- Availability of the positive transported prefixes identifies the score
with existence of a journey in the transported pairing. -/
theorem active_exact (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    (x : Tick) (n : ℕ) : n ≤ p v x ↔ ∃ y, journey (moved F (U v)) n x y := by
  constructor
  · intro bound
    by_cases pos : 0 < n
    · exact ((len.exact v x n).mp bound n pos le_rfl).1
    · have zero : n = 0 := by omega
      exact ⟨x, by rw [zero]; rfl⟩
  · rintro ⟨y, run⟩
    obtain ⟨a, go, start, _⟩ := journey_run run
    apply (len.exact v x n).mpr
    intro k pos within
    have initial : follows (moved F (U v)) k a := fun i hi => go i (hi.trans_le within)
    have part : journey (moved F (U v)) k x (a k) := start ▸ follows_journey initial
    exact ⟨⟨a k, part⟩, all k x (a k) pos part⟩

/-- At a point of a complete transported path, the score is the distance
to its terminal stop. -/
theorem active_stop_distance (pair : Paired (moved F (U v))) (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    {n : ℕ} {a : ℕ → Tick} (done : complete (moved F (U v)) n a) (i : ℕ) (hi : i ≤ n) :
    p v (a i) = n - i := by
  apply le_antisymm
  · obtain ⟨_, run⟩ := (active_exact len all (a i) (p v (a i))).mp le_rfl
    obtain ⟨b, trace, start, _⟩ := journey_run run
    have bound := (trace_suffix pair done trace hi start).1
    omega
  · apply (active_exact len all (a i) (n - i)).mpr
    have trace : follows (moved F (U v)) (n - i) (fun j => a (i + j)) := by
      intro j hj
      have edge := done.1 (i + j) (by omega)
      simpa only [Nat.add_assoc] using edge
    exact ⟨a (i + (n - i)), by simpa only [Nat.add_zero] using follows_journey trace⟩

/-- The copy at a path position measures the distance to its stop, and the
opposite copy measures the distance to the initial stop. -/
theorem active_path_scores {u : Strip}
    (pair : Paired (moved F (U v))) (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    (h : Path (moved F (U v)) u) (x : Tick) (hx : x ∈ u.start) (i : ℕ) (hi : i ≤ u.len) :
    p v (u.route x i) = u.len - i ∧ p v (other (u.route x i)) = i := by
  have trace := h.trace x hx
  have backwards := active_stop_distance pair len all (reverse_complete pair trace)
    (u.len - i) (Nat.sub_le _ _)
  have backIndex : u.len - (u.len - i) = i := by omega
  exact ⟨active_stop_distance pair len all trace i hi,
    by simpa only [flipPath, backIndex] using backwards⟩

/-- Refining by the rows of the transported versions makes the selected
omission version constant on each copy of a band. -/
theorem active_scores {B : Cell} {T : Source B} {s : ℕ} (r : Record T m s)
    (pair : ∀ v, Paired (moved F (U v))) (len : Lengths F U X p w)
    (ties : ∀ v a, p v a = p (w a) a → w a ≤ v)
    (all : ∀ v k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    (W : Fin m → Set Strip) (til : ∀ v, Tiling (states r) (moved F (U v)) (W v)) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24 * (∑ v, (locations (W v)).ncard) + 6 * T.U.ncard ∧
      ∀ x y, constantOn G x y → w x = w y ∧ w (other x) = w (other y) := by
  obtain ⟨G, split, count, rows⟩ := row_overlay r W (fun v => moved F (U v)) til
  have onRow (v : Fin m) {u : Strip} (hu : u ∈ W v) {i : ℕ} (hi : i ≤ u.len)
      {x y : Tick} (hx : x ∈ row u i) (hy : y ∈ row u i) :
      p v x = p v y ∧ p v (other x) = p v (other y) := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have path := (til v).valid u hu
    have left := active_path_scores (pair v) len (all v) path a ha i hi
    have right := active_path_scores (pair v) len (all v) path b hb i hi
    exact ⟨left.1.trans right.1.symm, left.2.trans right.2.symm⟩
  refine ⟨G, split, count, ?_⟩
  rintro x y ⟨I, hI, hx, hy⟩
  have same (v : Fin m) : p v x = p v y ∧ p v (other x) = p v (other y) := by
    obtain ⟨u, hu, i, hi, on | opposite⟩ := rows I hI x hx y hy v
    · exact onRow v hu hi on.1 on.2
    · have backwards := onRow v hu hi opposite.1 opposite.2
      exact ⟨by simpa only [other_other] using backwards.2, backwards.1⟩
  exact ⟨same_winner len ties (fun v => (same v).1),
    same_winner len ties (fun v => (same v).2)⟩

/-- An old-only segment meets both usable-length tests as soon as its
transported journeys are available and the fresh-edge count passes. -/
theorem active_tests (pair : Paired (moved F (U v))) (len : Lengths F U X p w)
    (all : ∀ k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    {b n : ℕ} {a : ℕ → Tick}
    (sub : ∀ x y, V v x y → moved F (U v) x y ∨ E x y ∨ E y x)
    (go : follows (V v) n a) (few : ((Finset.range n).filter (newAt E a)).card < b) :
    tests b E p v a n := by
  refine ⟨few, ?_⟩
  intro l r lr rn oldOnly
  have trace : follows (moved F (U v)) (r - l) (fun i => a (l + i)) := by
    intro i hi
    have edge := go (l + i) (by omega)
    have allowed := (sub _ _ edge).resolve_right (oldOnly (l + i) (by omega) (by omega))
    simpa only [Nat.add_assoc] using allowed
  have endIndex : l + (r - l) = r := by omega
  have run : journey (moved F (U v)) (r - l) (a l) (a r) := by
    simpa only [Nat.add_zero, endIndex] using follows_journey trace
  exact ⟨(active_exact len all (a l) (r - l)).mpr ⟨a r, run⟩,
    (active_exact len all (other (a r)) (r - l)).mpr ⟨other (a l), journey_reverse pair run⟩⟩

end Lax610153Proofs
