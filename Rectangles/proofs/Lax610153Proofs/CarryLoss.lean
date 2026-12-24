import Lax610153.Versions
import Lax610153Proofs.RequiredUpdate
import Lax610153Proofs.SpendSum

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions Lax610153.Groups
open Lax610153.Combs Lax610153.Transfer Lax610153.Predecessor Lax610153.Update
open Lax610153.Subdivision Lax610153.Required Lax610153.Deletions
open Lax610153.Versions Lax610153.Walks Lax610153.Availability
open scoped BigOperators

variable {ι : Type} {B : Cell} {S : ι → Segment} {q t : State ι} {d : ℕ}
variable {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {m s : ℕ} {r : Record A m s} {u : Record T m s} {old next U : Systems m}

/-- Containment of all transferred pairs retains previously represented
teeth whose two arms remain supported. -/
theorem carry_retained (step : GeometricStep S t d G T H J K) (keep : A.D ⊆ T.D)
    (marks : A.M ⊆ T.M)
    (carry : ∀ v x y, moved (change G J r.R u.R) (old v) x y → next v x y) :
    ∀ v j, represented A r.R (old v) j → j ∉ discarded T → represented T u.R (next v) j := by
  intro v j earlier supported
  exact represented_mono (carry v) (keep_required step keep marks earlier supported)

/-- Extending a version's inserted relation can only reduce the newly lost
teeth. -/
theorem carry_new_losses [DecidableEq ι] (q t : State ι) (sub : ∀ v x y, U v x y → next v x y)
    (fin : ∀ v, (losses A T u.R U v).Finite)
    (loss : s * (∑ v, (losses A T u.R U v).ncard) ≤ (2*s+5*m) * (q.free \ t.free).card) :
    (∀ v, (losses A T u.R next v).Finite) ∧
    s * (∑ v, (losses A T u.R next v).ncard) ≤ (2*s+5*m) * (q.free \ t.free).card := by
  have included (v : Fin m) : losses A T u.R next v ⊆ losses A T u.R U v := by
    intro j hj
    exact ⟨hj.1, fun h => hj.2 (represented_mono (sub v) h)⟩
  exact ⟨fun v => (fin v).subset (included v),
    (Nat.mul_le_mul_left s
      (Finset.sum_le_sum (fun v _ => Set.ncard_le_ncard (included v) (fin v)))).trans loss⟩

/-- Charge each missing tooth to an earlier missing tooth, a loss at insertion,
or an arm discarded by the current geometric step. -/
theorem carry_loss [DecidableEq ι] (step : GeometricStep S t d G T H J K) (keep : A.D ⊆ T.D)
    (marks : A.M ⊆ T.M) (sub : ∀ v x y, U v x y → next v x y)
    (carry : ∀ v x y, moved (change G J r.R u.R) (old v) x y → next v x y)
    (fin : ∀ v, (losses A T u.R U v).Finite)
    (loss : s * (∑ v, (losses A T u.R U v).ncard) ≤ (2*s+5*m) * (q.free \ t.free).card) :
    s * (∑ v, {j ∈ T.D \ T.M | ¬represented T u.R (next v) j}.ncard) ≤
      s * (∑ v, {j ∈ A.D \ A.M | ¬represented A r.R (old v) j}.ncard) +
        (2*s+5*m) * (q.free \ t.free).card + (s*m*64) * T.M.ncard := by
  obtain ⟨nextFinite, nextLoss⟩ := carry_new_losses q t sub fin loss
  obtain ⟨discardedFinite, discardedBound⟩ := discarded_count step
  apply spend_sum _ _ (fun v => (losses A T u.R next v).ncard) _ nextLoss
  intro v
  let earlier : Set Rod := {j ∈ A.D \ A.M | ¬represented A r.R (old v) j}
  let missing : Set Rod := {j ∈ T.D \ T.M | ¬represented T u.R (next v) j}
  let lost := losses A T u.R next v
  have earlierFinite : earlier.Finite := A.plan.diagram.finite.subset (fun _ h => h.1.1)
  have inclusion : missing ⊆ (earlier ∪ lost) ∪ discarded T := by
    intro j hj
    by_cases gone : j ∈ discarded T
    · exact Or.inr gone
    by_cases before : j ∈ A.D
    · exact Or.inl (Or.inl ⟨⟨before, fun hm => hj.1.2 (marks hm)⟩,
        fun h => hj.2 (carry_retained step keep marks carry v j h gone)⟩)
    · exact Or.inl (Or.inr ⟨⟨hj.1, before, gone⟩, hj.2⟩)
  change missing.ncard ≤ earlier.ncard + lost.ncard + 64 * T.M.ncard
  calc
    missing.ncard ≤ ((earlier ∪ lost) ∪ discarded T).ncard :=
      Set.ncard_le_ncard inclusion ((earlierFinite.union (nextFinite v)).union discardedFinite)
    _ ≤ (earlier ∪ lost).ncard + (discarded T).ncard := Set.ncard_union_le _ _
    _ ≤ earlier.ncard + lost.ncard + 64 * T.M.ncard :=
      Nat.add_le_add (Set.ncard_union_le _ _) discardedBound

end Lax610153Proofs
