import Lax610153Proofs.CodedSchedule
import Lax610153Proofs.CostTransfer
import Lax610153Proofs.CostReverse
import Lax610153Proofs.ComposeBands
import Lax610153Proofs.DomainCost
import Lax610153Proofs.StripDomain

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Traversals Lax610153.Readings Lax610153.WindowTests Lax610153.CodedLevels
open Lax610153.ReturnTests Lax610153.StripPolicy Lax610153.Availability Lax610153.Deletions
open Lax610153.Strips Lax610153.BandMaps Lax610153.Refinement
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.Transfer Lax610153.Subdivision
open Lax610153.Update Lax610153.Required Lax610153.Levels Lax610153.Versions
open scoped Classical

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s N k : ℕ}
variable {P F E : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {A T : Source B} {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {α : Type} [Fintype α] {q t : State ι} {d : ℕ}

variable [DecidableEq ι] {r : Record A m s} {u : Record T m s} {v : Fin m}

theorem move_cost {a b : ℕ} (f : Cost F a) (p : Cost P b) : Cost (moved F P) (a+b+a) := by
  have eq : moved F P = compose (compose (Function.swap F) P) F := by
    funext x y
    apply propext
    constructor
    · rintro ⟨u,v,hx,hy,l⟩
      exact ⟨v,⟨u,hx,l⟩,hy⟩
    · rintro ⟨v,⟨u,hx,l⟩,hy⟩
      exact ⟨u,v,hx,hy,l⟩
  rw [eq]
  exact cost_compose (cost_compose (cost_reverse f) p) f

theorem old_moved (r : Record A m s) (u : Record T m s) (v : Fin m)
    (eq : u.P = joined F r.P E) :
    Paired (moved F (r.U v)) ∧ (∀ x y, moved F (r.U v) x y → u.P x y) := by
  have sub (x y) (h : moved F (r.U v) x y) : u.P x y := by
    obtain ⟨a,b,hx,hy,ab⟩ := h
    rw [eq]
    exact Or.inl ⟨a,b,hx,hy,r.sub _ _ _ ab⟩
  refine ⟨⟨?_,⟨?_,?_⟩,?_⟩,sub⟩
  · rintro x y ⟨a,b,hx,hy,ab⟩
    exact ⟨b,a,hy,hx,(r.version v).reverse _ _ ab⟩
  · exact fun _ _ _ a b => u.pairs.matching.1 _ _ _ (sub _ _ a) (sub _ _ b)
  · exact fun _ _ _ a b => u.pairs.matching.2 _ _ _ (sub _ _ a) (sub _ _ b)
  · exact fun x h => u.pairs.different _ (sub _ _ h)

/-- Count surviving old domains by composing transfer, pairing and
inverse transfer. This cuts both ends and accounts for positions
that split between two panels. -/
theorem carried_domains (step : GeometricStep S t d G T H J K)
    (pr : Progress q t G H J K r u) {V : Set Strip}
    (til : Tiling (states r) (r.U v) V) :
    let a := (links G).ncard
    let b := 24 * (2 * (locations V).ncard + 2 * r.D.ncard) + 6 * A.U.ncard
    domainCost (moved (change G J r.R u.R) (r.U v)) (a+b+a) := by
  have sub := r.sub v
  have bound := strip_domain (r.version _) til
    (fun x y xy => pair_inside r x y (sub _ _ xy)) (fun _ hx => hx)
  have old := cost_from_domain r (r.version v) sub bound
  exact domain_from_cost (move_cost (cost_transfer step.transfer pr.bounded) old)

theorem tile_by_cost (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    {z : ℕ} (cost : domainCost P z) (few : short P k) :
    ∃ V, Tiling (states r) P V ∧ (∀ v ∈ V, v.len ≤ k) ∧
      (locations V).ncard ≤ (k+1)^2 * (24 * (z + 2 * r.D.ncard) + 6 * A.U.ncard) := by
  obtain ⟨F,fin,le,bands,dom⟩ := cost
  obtain ⟨V,til,small,bound,_⟩ :=
    bounded_strips r p sub F fin bands (fun x => by rw [dom]; rfl) few
  exact ⟨V,til,small,bound.trans (Nat.mul_le_mul_left _ (by omega))⟩

end Lax610153Proofs
