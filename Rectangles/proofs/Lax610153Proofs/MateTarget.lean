import Lax610153Proofs.MateWalk
import Lax610153.MixedCost
namespace Lax610153Proofs.MateRound
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.Versions (Record)
open Lax610153.Strips Lax610153.BandMaps Lax610153.Paths
open Lax610153.ItineraryWindows Lax610153.CyclicStrip Lax610153.StripFamily
open Lax610153.Returns Lax610153.ReturnBands
open scoped Classical
variable {B : Cell} {A : Source B} {m s z : ℕ} {r : Record A m s}
variable {P Q : Lax610153.Walks.System} {W : Set Strip} {D : Set Tick} {S : Strip}

open Lax610153.Availability Lax610153.MixedCost Lax610153.Extensions
open Lax610153.Versions (base)
open MateWalk
/-- Conclusion for one version before reattaching the intact transferred cycles. -/
def Contracted (r : Record A m s) (P Q E : Lax610153.Walks.System)
    (t b : ℕ) (N : Layer s) : Prop :=
  Ready r N (repack r t b) ∧
  (∀ x y, P x y → protectedPairs N x y) ∧
  (∀ x y, N.path x y → P x y ∨ Q x y) ∧
  (∀ x, onRing N.rings x → ∃ a b, (P a b ∨ Q a b) ∧ a.1 = x.1) ∧
  ∀ x n, certified N x n → ∃ a, a 0 = x ∧ follows (join P Q) n a ∧
    (indices E a n).card < base s

def Contraction (r : Record A m s) (P Q E : Lax610153.Walks.System)
    (t b : ℕ) : Prop :=
  ∀ (V : Finset Rod) (a b' : Rod → Tick),
  (∀ i ∈ V, Q (a i) (b' i)) →
  ∃ N : Layer s, Contracted r P Q E t b N ∧
    ∃ bad : Finset Rod, bad ⊆ V ∧ m*bad.card ≤ 2*V.card ∧
      ∀ i ∈ V, i ∉ bad → protectedPairs N (a i) (b' i)

def CanContract (u : Record A m s) :=
  ∀ (P Q E : Lax610153.Walks.System) (W : Set Strip) (t b : ℕ),
    Tiling (states u) P W → Paired P → Paired Q →
    (∀ x y, P x y → u.P x y) → (∀ x y, Q x y → u.P x y) →
    (∀ x y, Q x y → stop P x) → (∀ x y, P x y → ¬ (E x y ∨ E y x)) →
    short P ((base s)^m) → (locations W).ncard ≤ t → domainCost Q b → Contraction u P Q E t b

end Lax610153Proofs.MateRound
