import Lax610153.CyclicStrip
import Lax610153Proofs.TransferBreak

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Paths
open Lax610153.CyclicStrip Lax610153.PositionTests

private def stripRow {s : ℕ} (C : Cycle s) (D : Set Tick) (i : ℕ) (a : Tick) : Prop :=
  ∃ x ∈ D, C.row i x = a

private theorem strip_row_unique {s : ℕ} {C : Cycle s} {D : Set Tick} (c : Regular C)
    (sub : D ⊆ C.base) {i j : ℕ} (hi : i < C.len) (hj : j < C.len) {a : Tick}
    (ha : stripRow C D i a) (hb : stripRow C D j a) : i = j := by
  obtain ⟨x, hx, xa⟩ := ha
  obtain ⟨y, hy, ya⟩ := hb
  exact (c.unique i hi j hj x (sub hx) y (sub hy) (by rw [xa, ya])).1

private theorem strip_row_other_disjoint {s : ℕ} {C : Cycle s} {D : Set Tick}
    (c : Regular C) (sub : D ⊆ C.base) {i j : ℕ} (hi : i < C.len) (hj : j < C.len) {a : Tick}
    (ha : stripRow C D i a) (hb : stripRow C D j (other a)) : False := by
  obtain ⟨x, hx, xa⟩ := ha
  obtain ⟨y, hy, ya⟩ := hb
  obtain ⟨same, parameter⟩ := c.unique i hi j hj x (sub hx) y (sub hy) (by rw [xa, ya]; rfl)
  subst j
  subst y
  have eq := congrArg Prod.snd (xa.symm.trans ya)
  obtain ⟨p, b⟩ := a
  cases b <;> cases eq

private theorem strip_next {s : ℕ} {C : Cycle s} {x y : Tick} {i j : ℕ}
    (step : advance C x i y j) : (i + 1) % C.len = j := by
  rcases step with ⟨hi, _, rfl⟩ | ⟨hi, _, rfl⟩
  · exact Nat.mod_eq_of_lt hi
  · rw [hi, Nat.mod_self]

private theorem strip_reflect_index {n i j : ℕ} (hi : i < n) (hj : (i + 1) % n = j) :
    (n - 1 - j + 1) % n = n - 1 - i := by
  rcases (Nat.succ_le_of_lt hi).lt_or_eq with lt | eq
  · rw [Nat.mod_eq_of_lt lt] at hj
    rw [show n - 1 - j + 1 = n - 1 - i by omega, Nat.mod_eq_of_lt (by omega)]
  · change i + 1 = n at eq
    rw [eq, Nat.mod_self] at hj
    rw [show n - 1 - j + 1 = n by omega, Nat.mod_self]
    omega

private theorem strip_hit_index {n j g : ℕ} (hj : j < n) (hg : g < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (j + k) % n = g := by
  by_cases lt : j < g
  · exact ⟨g - j, by omega, by omega,
      by rw [show j + (g - j) = g by omega, Nat.mod_eq_of_lt hg]⟩
  · refine ⟨n - j + g, by omega, by omega, ?_⟩
    rw [show j + (n - j + g) = g + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hg]

private theorem strip_trace {n j : ℕ} {S : ℕ → ℕ → Prop} (hn : 0 < n) (hj : j < n)
    (first : S 0 j) (step : ∀ i < n, ∀ k < n, S i k → S (i + 1) ((k + 1) % n)) :
    ∀ i ≤ n, S i ((j + i) % n) := by
  intro i
  induction i with
  | zero => exact fun _ => by simpa only [Nat.add_zero, Nat.mod_eq_of_lt hj] using first
  | succ i ih =>
    intro hi
    have h := step i hi _ (Nat.mod_lt _ hn) (ih (by omega))
    simpa only [Nat.mod_add_mod, Nat.add_assoc] using h

/-- A row with no jointly transferred positions bounds the length of every
transferred walk on these cyclic strip edges. -/
theorem broken_strip {s : ℕ} {C : Cycle s} {D : Set Tick} {F : Lax610153.Walks.System}
    (c : Regular C) (sub : D ⊆ C.base) (proj : Projects F)
    (gap : ∃ i < C.len, ∀ x ∈ D, ¬together F (C.row i x).1) :
    short (moved F (edges C D)) C.len := by
  obtain ⟨g, hg, missing⟩ := gap
  have miss (x : Tick) (mem : stripRow C D g x) : ¬together F x.1 := by
    obtain ⟨y, hy, rfl⟩ := mem
    exact missing y hy
  have forward {i : ℕ} (hi : i < C.len) {a b : Tick} (ha : stripRow C D i a)
      (e : edges C D a (other b)) : stripRow C D ((i + 1) % C.len) b := by
    rcases e with e | e
    · obtain ⟨x, hx, j, hj, y, hy, k, _, step, start, finish⟩ := e
      rw [strip_row_unique c sub hi hj ha ⟨x, hx, start⟩, strip_next step]
      exact ⟨y, hy, other_injective finish⟩
    · obtain ⟨_, _, _, _, y, hy, k, hk, _, _, finish⟩ := e
      have eq : C.row k y = other a := by rw [← finish, other_other]
      exact (strip_row_other_disjoint c sub hi hk ha ⟨y, hy, eq⟩).elim
  have backward {i : ℕ} (hi : i < C.len) {a b : Tick} (ha : stripRow C D i (other a))
      (e : edges C D a (other b)) :
      ∃ j < C.len, (j + 1) % C.len = i ∧ stripRow C D j (other b) := by
    rcases e with e | e
    · obtain ⟨x, hx, j, hj, _, _, _, _, _, start, _⟩ := e
      exact (strip_row_other_disjoint c sub hj hi ⟨x, hx, start⟩ ha).elim
    · obtain ⟨x, hx, j, hj, y, hy, k, hk, step, start, finish⟩ := e
      have eq : C.row k y = other a := by rw [← finish, other_other]
      exact ⟨j, hj, (strip_next step).trans (strip_row_unique c sub hk hi ⟨y, hy, eq⟩ ha),
        x, hx, start⟩
  intro m a walk
  by_contra! long
  have initial : follows (moved F (edges C D)) (C.len + 1) a :=
    fun i hi => walk i (by omega)
  obtain ⟨b, run, _, _, interior⟩ := moved_interior proj (follows_journey initial)
  rcases run 0 (Nat.succ_pos C.len) with e | e
  · obtain ⟨x, hx, j, hj, _, _, _, _, _, start, _⟩ := e
    have track := strip_trace (S := fun i k => stripRow C D k (b i)) c.positive hj
      ⟨x, hx, start⟩ (fun i hi k hk mem => forward hk mem (run i (by omega)))
    obtain ⟨i, pos, le, hit⟩ := strip_hit_index hj hg
    exact miss (b i) (hit ▸ track i le) (interior i pos le)
  · obtain ⟨_, _, _, _, y, hy, j, hj, _, _, finish⟩ := e
    let S (i k : ℕ) := stripRow C D (C.len - 1 - k) (other (b i))
    have first : S 0 (C.len - 1 - j) := by
      change stripRow C D (C.len - 1 - (C.len - 1 - j)) (other (b 0))
      rw [show C.len - 1 - (C.len - 1 - j) = j by omega]
      exact ⟨y, hy, by rw [← finish, other_other]⟩
    have next (i : ℕ) (hi : i < C.len) (k : ℕ) (hk : k < C.len)
        (mem : S i k) : S (i + 1) ((k + 1) % C.len) := by
      obtain ⟨l, hl, index, atRow⟩ := backward (show C.len - 1 - k < C.len by omega)
        mem (run i (by omega))
      have reflect := strip_reflect_index hl index
      change stripRow C D (C.len - 1 - ((k + 1) % C.len)) (other (b (i + 1)))
      rw [show (k + 1) % C.len = C.len - 1 - l by
        simpa only [show C.len - 1 - (C.len - 1 - k) = k by omega] using reflect]
      rwa [show C.len - 1 - (C.len - 1 - l) = l by omega]
    have track := strip_trace c.positive (show C.len - 1 - j < C.len by omega) first next
    obtain ⟨i, pos, le, hit⟩ := strip_hit_index
      (show C.len - 1 - j < C.len by omega) (show C.len - 1 - g < C.len by omega)
    have mem := track i le
    rw [hit] at mem
    change stripRow C D (C.len - 1 - (C.len - 1 - g)) (other (b i)) at mem
    rw [show C.len - 1 - (C.len - 1 - g) = g by omega] at mem
    exact miss (other (b i)) mem (interior i pos le)

end Lax610153Proofs
