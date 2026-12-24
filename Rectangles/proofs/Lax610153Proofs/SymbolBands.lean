import Lax610153Proofs.BothWindows
import Lax610153Proofs.ReflectStop
import Lax610153.StripPolicy

namespace Lax610153Proofs
open Lax610153.Readings Lax610153.Traversals Lax610153.Bands Lax610153.TimeRanges
open Lax610153.Groups
open Lax610153.Versions (Record)
open Lax610153.Predecessor Lax610153.Walks Lax610153.ItineraryWindows

variable {B : Cell} {A : Source B} {m s : ℕ} {P : Lax610153.Walks.System}
variable {F : Set (Set Tick)} {α : Type}

theorem symbol_bands (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (h : Charts (states r) P F) (name : Tick → α)
    (color : ∀ x y, constantOn F x y → name x = name y)
    (swap : ∀ x y, constantOn F x y → name (other x) = name (other y)) (k : ℕ) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 2 * (k + 2) * F.ncard ∧
      ∀ I ∈ G, ∀ a ∈ I, ∀ b ∈ I, ∀ u v, P a u → P b v →
        symbol P name k (a, u) = symbol P name k (b, v) := by
  obtain ⟨G, split, count, windows⟩ := both_windows r p sub h (k + 1)
  refine ⟨G, split, ?_, ?_⟩
  · simpa only [Nat.add_assoc] using count
  · intro I hI a ha b hb u v au bv
    have stepA : turn P a = other u := congrArg other (mate_edge p au)
    have stepB : turn P b = other v := congrArg other (mate_edge p bv)
    have after_step (i : ℕ) (hi : i ≤ k) :
        constantOn F (route P (other u) i) (route P (other v) i) := by
      have atNext := (windows I hI a ha b hb (i + 1) (Nat.succ_le_succ hi)).1
      simpa only [route_first, stepA, stepB] using atNext
    have first : side P name k a = side P name k b := by
      apply Prod.ext
      · exact color _ _ (windows I hI a ha b hb 0 (Nat.zero_le _)).1
      · funext i
        have hi : i.val ≤ k + 1 := (Nat.le_of_lt_succ i.isLt).trans (Nat.le_succ k)
        exact color _ _ (windows I hI a ha b hb i.val hi).2
    have second : side P name k u = side P name k v := by
      apply Prod.ext
      · simpa only [side, route_zero, other_other] using swap _ _ (after_step 0 (Nat.zero_le _))
      · funext i
        exact color _ _ (after_step i.val (Nat.le_of_lt_succ i.isLt))
    exact Prod.ext first second

end Lax610153Proofs
