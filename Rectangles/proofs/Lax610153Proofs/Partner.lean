import Lax610153.Atlas
import Lax610153Proofs.Classification
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas Lax610153.Patterns

variable {B R Q T : Cell} {D M : Set Rod} {E : Set Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {d e a : Dir}

/-- The other sector at a mixed corner belongs to a different tile
and gives a mixed corner of that tile. -/
theorem other_tile (c : Plan B D M E F L) (hr : R ∈ F) (hd : MixedAt (L R) d) :
    ∃ Q ∈ F, R ≠ Q ∧ ∃ e, MixedAt (L Q) e ∧ corner R d = corner Q e := by
  obtain ⟨w, hw, eq⟩ := (corner_mixed_iff c hr d).mp hd
  change stopAt w = corner R d at eq
  obtain ⟨f, inj, sectors, cover⟩ := stop_pair c hw
  obtain ⟨b, fb, _⟩ := cover R hr d eq.symm
  obtain ⟨hq, qStop⟩ := sectors (!b)
  refine ⟨f (!b), hq, ?_, atStop w (!b), ?_, eq.symm.trans qStop.symm⟩
  · exact fun rq => Bool.self_ne_not b (inj (fb.trans rq))
  · exact (corner_mixed_iff c hq _).mpr ⟨w, hw, qStop.symm⟩

/-- A mixed corner has only one other incident tile. -/
theorem unique_other (c : Plan B D M E F L) (hr : R ∈ F) (hq : Q ∈ F) (ht : T ∈ F)
    (hd : MixedAt (L R) d) (nq : R ≠ Q) (nt : R ≠ T)
    (eq : corner R d = corner Q e) (et : corner R d = corner T a) : Q = T := by
  obtain ⟨w, hw, stop⟩ := (corner_mixed_iff c hr d).mp hd
  change stopAt w = corner R d at stop
  obtain ⟨f, _, _, cover⟩ := stop_pair c hw
  obtain ⟨b, fb, _⟩ := cover R hr d stop.symm
  obtain ⟨j, fj, _⟩ := cover Q hq e (stop.trans eq).symm
  obtain ⟨k, fk, _⟩ := cover T ht a (stop.trans et).symm
  have hj : j = !b := Bool.eq_not_of_ne fun same => nq (fb.symm.trans (same ▸ fj))
  have hk : k = !b := Bool.eq_not_of_ne fun same => nt (fb.symm.trans (same ▸ fk))
  exact fj.symm.trans ((congrArg f (hj.trans hk.symm)).trans fk)

/-- The two sectors at a stop account for every tile incident to it. -/
theorem stop_cover (c : Plan B D M E F L) : ∀ w ∈ E, ∃ f : Bool → Cell,
    ∀ R ∈ F, ∀ d, corner R d = stopAt w → ∃ a, f a = R := by
  intro w hw
  obtain ⟨f, _, _, cover⟩ := stop_pair c hw
  refine ⟨f, ?_⟩
  intro R hr d eq
  obtain ⟨a, ea, _⟩ := cover R hr d eq
  exact ⟨a, ea⟩

end Lax610153Proofs
