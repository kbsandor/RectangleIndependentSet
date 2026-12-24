import Lax610153Proofs.ExtendEndpoints
import Lax610153Proofs.FastIsolation
import Lax610153Proofs.FastLiftGrowth

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Spines
open Lax610153.SegmentTrees Lax610153.SegmentDissection Lax610153.FastLift

/-- Absorb the extra bit of the binary length when k is at least two. -/
theorem single_exponential {C k W : ℕ} (hk : 2 ≤ k)
    (h : W ≤ 2^(C*k*(Nat.log 2 k + 1))) : W ≤ 2^((2*C)*k*Nat.log 2 k) := by
  have hlog : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by simpa using hk)
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  calc
    C*k*(Nat.log 2 k + 1) ≤ C*k*(2 * Nat.log 2 k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Lemma 3.1 for arbitrary endpoints. A leaf open around an extended
segment is also open around the corresponding original segment. -/
theorem segment_dissection_lemma : SegmentDissectionLemma := by
  refine ⟨2*90000000000,fun k hk => ⟨budget k,
    single_exponential (by omega) (fast_budget_growth k (by omega)),?_⟩⟩
  intro ι B frame S V h
  obtain ⟨U,input,extendsAll⟩ := extend_endpoints h
  obtain ⟨T,sub,kept,L,leaf,tree,inj,inside⟩ :=
    fast_segment_bound k (by omega) ι B frame U V input
  refine ⟨T,sub,?_,L,leaf,tree,inj,fun i hi =>
    ⟨(inside i hi).1,(extendsAll i (sub hi)).trans (inside i hi).2⟩⟩
  have pos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (one_div_le_one_div_of_le pos (by linarith : (k : ℚ) ≤ 64*k)) _)
    (by positivity)).trans kept

end Lax610153Proofs
