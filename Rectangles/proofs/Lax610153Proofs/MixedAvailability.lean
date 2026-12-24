import Lax610153Proofs.ActualTrace
import Lax610153Proofs.LongestRun
import Lax610153Proofs.OldInvariant
import Lax610153Proofs.OldLengths

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Availability
open scoped Classical

variable {m s b : ℕ} {F E P : Lax610153.Walks.System} {U U' : Systems m}
variable {X : ListOfWalks m} {p : Scores m} {winner : Tick → Fin m}

/-- The trace is identical through the chosen length in every version
in which the walk is present. The tests need no data after its end. -/
private theorem common_tests {v : Fin m} {n : ℕ} {a : ℕ → Tick}
    (det : PartialMatching P) (sub : ∀ v x y, U' v x y → P x y) (h : follows P n a)
    (ok : admitted b E p U' v (a 0) n) :
    follows (U' v) n a ∧ tests b E p v a n := by
  obtain ⟨t,start,follow,count,intervals⟩ := ok
  have same := actual_trace det (a := t) (b := a)
    (fun i hi => sub _ _ _ (follow i hi)) h start
  have iffAt (i) (hi : i < n) : newAt E t i ↔ newAt E a i := by
    unfold newAt
    rw [same i hi.le,same (i+1) hi]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [← same i hi.le,← same (i+1) hi]
    exact follow i hi
  · have eq : (Finset.range n).filter (newAt E t) = (Finset.range n).filter (newAt E a) :=
      Finset.filter_congr (fun i hi => iffAt i (Finset.mem_range.mp hi))
    rwa [← eq]
  · intro l r lr rn old
    rw [← same l (lr.trans rn),← same r rn]
    exact intervals l r lr rn (fun i li ir e => old i li ir ((iffAt i (ir.trans_le rn)).mp e))

/-- Lines 736–752 for walks of the actual partial matching. The omitted
version supplies a further copy of the longest old part, even for a run
at either endpoint. Empty old parts are allowed. -/
theorem admitted_invariant (hb : 0 < b) (old : invariant b X) (f : PartialMatching F)
    (len : Lengths F U X p winner) (det : PartialMatching P)
    (sub : ∀ v a b, U' v a b → P a b) (omitRule : excludes E winner U') :
    invariant b (admitted b E p U') := by
  intro x n W ne all
  obtain ⟨w,hw⟩ := ne
  obtain ⟨a,rfl,fa,testsA⟩ := all w hw
  have followsA : follows P n a := fun i hi => sub _ _ _ (fa i hi)
  have each v (hv : v ∈ W) := common_tests det sub followsA (all v hv)
  have proj := projected_bound hb old f len
  by_cases new : ∃ i < n, newAt E a i
  · obtain ⟨l,r,lr,rn,run,edge,size⟩ := longest_run n b (newAt E a) new testsA.1
    have long v (hv : v ∈ W) := (each v hv).2.2 l r lr rn run
    have gain (u : Tick) (out : winner u ∉ W) (covers : ∀ v ∈ W, r-l ≤ p v u) :
        n < b ^ (m - W.card) :=
      mixed_walk_bound W (winner u) (fun v => p v u) ⟨w,hw⟩ out
        (fun v => len.best v u) covers (proj u (r-l)) size
    rcases edge with ⟨pos,k⟩ | ⟨lt,k⟩
    · apply gain (a l) _ (fun v hv => (long v hv).1)
      intro mem
      have miss := (omitRule _ _ _ ((each _ mem).1 (l-1) (by omega)) k).2
      rw [Nat.sub_add_cancel pos,other_other] at miss
      exact miss rfl
    · apply gain (other (a r)) _ (fun v hv => (long v hv).2)
      intro mem
      exact (omitRule _ _ _ ((each _ mem).1 r lt) k).1 rfl
  · apply proj (a 0) n W ⟨w,hw⟩
    intro v hv
    have o := (each v hv).2.2 0 n (Nat.zero_le _) le_rfl
      (fun i _ hi e => new ⟨i,hi,e⟩)
    simpa only [Nat.sub_zero] using o.1

end Lax610153Proofs
