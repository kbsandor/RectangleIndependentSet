import Lax610153.CodedLevels
import Lax610153Proofs.PaintChart
import Lax610153Proofs.ReadTrace
import Lax610153Proofs.PathTiling
import Lax610153Proofs.StripExhaustion

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Traversals Lax610153.Readings Lax610153.WindowTests Lax610153.CodedLevels
open Lax610153.ReturnTests Lax610153.StripPolicy Lax610153.Availability Lax610153.Deletions
open Lax610153.Definitions Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.Transfer Lax610153.Subdivision
open Lax610153.Update Lax610153.Required Lax610153.Levels Lax610153.Versions
open scoped Classical

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s N k : ℕ}
variable {P F E : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {A T : Source B} {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {α : Type} [Fintype α] {q t : State ι} {d : ℕ}

variable [DecidableEq ι] {h u : Level S B m s} {g : Rules ι}

/-- Any individual version given by a finite union of departure
intervals and having bounded walks has a genuine path-strip tiling.
All traces are read in one of the two orientations of a single row sequence. -/
theorem bounded_strips (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (domains : Set (Set Tick)) (fin : domains.Finite)
    (shape : ∀ I ∈ domains, Band I) (dom : ∀ x, x ∈ ⋃₀ domains ↔ ∃ y, P x y)
    (few : short P k) :
    ∃ U, Lax610153.Strips.Tiling (states r) P U ∧ (∀ u ∈ U, u.len ≤ k) ∧
      (Lax610153.Strips.locations U).ncard ≤
        (k+1)^2 * (24 * (domains.ncard + 2 * r.D.ncard) + 6 * A.U.ncard) ∧
      ∀ n a, a 0 ∈ states r → follows P n a →
        ∃ u ∈ U, ∃ x ∈ u.start, ∃ i, i+n ≤ u.len ∧
          ((∀ j ≤ n, a j = u.route x (i+j)) ∨
           (∀ j ≤ n, a j = flipPath u.len (u.route x) (i+j))) := by
  have good (I) (hi : I ∈ domains) : Band I ∧ I ⊆ states r := by
    refine ⟨shape I hi,?_⟩
    intro x hx
    obtain ⟨y,xy⟩ := (dom x).mp (Set.mem_sUnion.mpr ⟨I,hi,hx⟩)
    exact pair_inside r _ _ (sub _ _ xy)
  obtain ⟨G,h,cost⟩ := domain_charts r sub domains fin good dom
  obtain ⟨U,t,le,num⟩ := path_tiling r p sub h few
  exact ⟨U,t,le,num.trans (Nat.mul_le_mul_left _ cost),fun _ _ a b =>
    strip_exhaustion p t h.flip a b⟩

end Lax610153Proofs
