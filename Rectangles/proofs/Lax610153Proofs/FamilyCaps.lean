import Lax610153.StripFamily

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.TimeRanges
open Lax610153.Walks Lax610153.Orientation Lax610153.Paths
open Lax610153.Bands Lax610153.BandMaps Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Versions (Record Initial base)

variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
variable {M : Fin m → Layer s}

theorem family_singleton (h : Lax610153.StripFamily.valid r M z) (v : Fin m) {x : Tick} {n : ℕ}
    (walk : certified (M v) x n) : n < (base s) ^ (m - 1) := by
  classical
  have bound := h.2 x n {v} (Finset.singleton_nonempty v)
    (fun u hu => (Finset.mem_singleton.mp hu).symm ▸ walk)
  simpa only [Finset.card_singleton] using bound

/-- Traversing the consecutive rows requires no return, so the same
availability bound controls both the number of rows and the path lengths. -/
theorem family_caps (hs : 0 < s) (h : Lax610153.StripFamily.valid r M z) (v : Fin m) :
    (∀ x n, certified (M v) x n → n < (base s) ^ m) ∧
    (∀ C ∈ (M v).rings, C.len ≤ (base s) ^ m) ∧ short (M v).path ((base s) ^ m) := by
  have basePos : 0 < base s := Nat.mul_pos (by decide) (pow_pos hs 3)
  have power : (base s) ^ (m - 1) ≤ (base s) ^ m :=
    Nat.pow_le_pow_right basePos (Nat.sub_le m 1)
  have cap : ∀ x n, certified (M v) x n → n < (base s) ^ m :=
    fun _ _ walk => (family_singleton h v walk).trans_le power
  refine ⟨cap, ?_, ?_⟩
  · intro C hC
    have reg := (h.1 v).cycles.regular C hC
    obtain ⟨x, hx⟩ := reg.band.nonempty
    let a (i : ℕ) := C.row i x
    have trace : follows (edges C C.base) (C.len - 1) a := by
      intro i hi
      have next : i + 1 < C.len := by omega
      exact Or.inl ⟨x, hx, i, by omega, x, hx, i + 1, next,
        Or.inl ⟨next, rfl, rfl⟩, rfl, rfl⟩
    have shortEnough : C.len - 1 ≤ s * C.len := by
      have len : C.len ≤ s * C.len := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right C.len hs
      exact (Nat.sub_le _ _).trans len
    have lt := cap (a 0) (C.len - 1) ⟨a, rfl, Or.inr ⟨C, hC, shortEnough, trace⟩⟩
    omega
  · intro n a walk
    exact (cap (a 0) n ⟨a, rfl, Or.inl walk⟩).le

/-- The initial layer has no protected pairs and certifies only empty walks. -/
theorem family_start (_init : Initial A r) (hs : 0 < s) :
    Lax610153.StripFamily.valid r (fun _ => ⟨fun _ _ => False, ∅⟩) 0 := by
  refine ⟨?_, ?_⟩
  · intro v
    refine ⟨?_, ?_, fun _ _ h => h.elim, fun _ _ h => h.elim, ?_, ?_⟩
    · refine ⟨Set.finite_empty, ?_, ?_, ?_, ?_⟩ <;> simp
    · exact ⟨fun _ _ h => h.elim, ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩, fun _ h => h⟩
    · exact ⟨∅, Set.finite_empty, by simp, by simp, by simp [dom]⟩
    · simp
  · intro x n W nonempty certifies
    obtain ⟨v, hv⟩ := nonempty
    cases n with
    | zero => exact pow_pos (Nat.mul_pos (by decide) (pow_pos hs 3)) _
    | succ n =>
      obtain ⟨a, _, trace | ⟨C, hC, _, _⟩⟩ := certifies v hv
      · exact (trace 0 (Nat.succ_pos _)).elim
      · exact (Set.notMem_empty C hC).elim

end Lax610153Proofs
