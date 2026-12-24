import Lax610153.Paths
import Lax610153Proofs.ProjectWalks

/-!
# A complete directed path is determined by any of its directed states
-/

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Paths

variable {P : Lax610153.Walks.System} {n k i j : ℕ} {a b : ℕ → Tick}

private theorem path_prefix (p : Paired P) (x : complete P n a) (y : complete P k b)
    (hi : i ≤ n) (hj : j ≤ k) (e : a i = b j) : i = j ∧ a 0 = b 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, e⟩
    | succ j =>
      have prev := p.reverse _ _ (y.1 j (by omega))
      rw [← e] at prev
      exact (x.2.1 _ prev).elim
  | succ i ih =>
    cases j with
    | zero =>
      have prev := p.reverse _ _ (x.1 i (by omega))
      rw [e] at prev
      exact (y.2.1 _ prev).elim
    | succ j =>
      have pre : a i = b j := by
        apply p.matching.2 (other (a (i + 1))) _ _ (x.1 i (by omega))
        rw [e]
        exact y.1 j (by omega)
      obtain ⟨same, first⟩ := ih (by omega) (by omega) pre
      exact ⟨congrArg Nat.succ same, first⟩

theorem path_unique (p : Paired P) (x : complete P n a) (y : complete P k b)
    (hi : i ≤ n) (hj : j ≤ k) (e : a i = b j) :
    i = j ∧ n = k ∧ ∀ r ≤ n, a r = b r := by
  obtain ⟨index, first⟩ := path_prefix p x y hi hj e
  have agree (r : ℕ) (hn : r ≤ n) (hk : r ≤ k) : a r = b r := by
    induction r with
    | zero => exact first
    | succ r ih =>
      have same := ih (by omega) (by omega)
      apply other_injective (p.matching.1 (a r) _ _ (x.1 r (by omega)) ?_)
      rw [same]
      exact y.1 r (by omega)
  have len : n = k := by
    apply le_antisymm
    · apply le_of_not_gt
      intro hkn
      have edge := x.1 k hkn
      rw [agree k hkn.le le_rfl] at edge
      exact y.2.2 _ edge
    · apply le_of_not_gt
      intro hnk
      have edge := y.1 n hnk
      rw [← agree n le_rfl hnk.le] at edge
      exact x.2.2 _ edge
  exact ⟨index, len, fun r hr => agree r hr (len ▸ hr)⟩

end Lax610153Proofs
