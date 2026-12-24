import Lax610153.Versions
import Lax610153Proofs.GeometricTransfer
import Lax610153Proofs.KeepTeeth

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions Lax610153.Groups
open Lax610153.Combs Lax610153.Transfer Lax610153.Predecessor Lax610153.Update
open Lax610153.Subdivision Lax610153.Children Lax610153.Required Lax610153.Deletions
open Lax610153.Versions

variable {ι : Type} {B : Cell} {S : ι → Segment} {q r' : State ι} {d : ℕ}
variable {A T : Source B} {N : Layout B} {G : Family A N}
variable {H : Entry → Set ℝ} {J L : Entry × Entry → Set ℝ}
variable {m s : ℕ} {old : Record A m s} {out : Record T m s}

/-- A version can miss an old unrepresented tooth, a newly lost tooth,
or a tooth discarded because it has an unsupported arm. -/
theorem spent_step [DecidableEq ι] (marks : A.M ⊆ T.M)
    (step : GeometricStep S r' d G T H J L) (progress : Progress q r' G H J L old out)
    (v : Fin m) :
    {j ∈ T.D \ T.M | ¬ represented T out.R (out.U v) j}.ncard ≤
      {j ∈ A.D \ A.M | ¬ represented A old.R (old.U v) j}.ncard +
        (losses A T out.R out.U v).ncard + 64 * T.M.ncard := by
  let earlier : Set Rod := {j ∈ A.D \ A.M | ¬ represented A old.R (old.U v) j}
  let lost := losses A T out.R out.U v
  let missing : Set Rod := {j ∈ T.D \ T.M | ¬ represented T out.R (out.U v) j}
  have earlierFinite : earlier.Finite := A.plan.diagram.finite.subset (fun _ h => h.1.1)
  have lostFinite : lost.Finite := progress.finite v
  obtain ⟨discardedFinite, bound⟩ := discarded_count step
  have inclusion : missing ⊆ (earlier ∪ lost) ∪ discarded T := by
    intro j hj
    by_cases gone : j ∈ discarded T
    · exact Or.inr gone
    by_cases before : j ∈ A.D
    · exact Or.inl (Or.inl ⟨⟨before, fun hm => hj.1.2 (marks hm)⟩,
        fun h => hj.2 (progress.retained v j h gone)⟩)
    · exact Or.inl (Or.inr ⟨⟨hj.1, before, gone⟩, hj.2⟩)
  change missing.ncard ≤ earlier.ncard + lost.ncard + 64 * T.M.ncard
  calc
    missing.ncard ≤ ((earlier ∪ lost) ∪ discarded T).ncard :=
      Set.ncard_le_ncard inclusion ((earlierFinite.union lostFinite).union discardedFinite)
    _ ≤ (earlier ∪ lost).ncard + (discarded T).ncard := Set.ncard_union_le _ _
    _ ≤ earlier.ncard + lost.ncard + 64 * T.M.ncard :=
      Nat.add_le_add (Set.ncard_union_le _ _) bound

end Lax610153Proofs
