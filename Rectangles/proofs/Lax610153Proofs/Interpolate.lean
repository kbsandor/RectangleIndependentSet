import Lax610153Proofs.MixedResults
import Mathlib.Tactic.Ring

namespace Lax610153Proofs

/-- A strictly ordered finite set of event pairs extends to an increasing
bijection of the line with finitely many positive affine pieces. -/
theorem interpolate_events (P : Finset (ℝ × ℝ))
    (ordered : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧
      (∀ p ∈ P, f p.1 = p.2) ∧
      ∃ S : Finset (ℝ × ℝ), ∀ x : ℝ, ∃ p ∈ S, 0 < p.1 ∧ f x = p.1 * x + p.2 := by
  classical
  have translate (Q : Finset (ℝ × ℝ)) (d : ℝ) (fit : ∀ p ∈ Q, p.1 + d = p.2) :
      ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧
        (∀ p ∈ Q, f p.1 = p.2) ∧
        ∃ S : Finset (ℝ × ℝ), ∀ x : ℝ, ∃ p ∈ S, 0 < p.1 ∧ f x = p.1 * x + p.2 := by
    refine ⟨fun x => x + d, fun _ _ h => add_lt_add_left h d, ?_, fit, {(1, d)}, ?_⟩
    · intro y
      exact ⟨y - d, sub_add_cancel y d⟩
    · intro x
      exact ⟨(1, d), Finset.mem_singleton_self _, zero_lt_one, by simp⟩
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases nonempty : P.Nonempty
    · obtain ⟨p, hp, maximal⟩ := P.exists_max_image Prod.fst nonempty
      let A := P.erase p
      have sub : A ⊆ P := Finset.erase_subset _ _
      by_cases previous : A.Nonempty
      · obtain ⟨q, hq, previousMax⟩ := A.exists_max_image Prod.fst previous
        have hqp : q.1 < p.1 ∧ q.2 < p.2 := by
          have ne := (Finset.mem_erase.mp hq).1
          exact (ordered q (sub hq) p hp ne).resolve_right
            (fun wrong => (not_lt_of_ge (maximal q (sub hq))) wrong.1)
        obtain ⟨g, hg, onto, old, S, pieces⟩ :=
          ih A (Finset.erase_ssubset hp) (fun u hu v hv hne => ordered u (sub hu) v (sub hv) hne)
        let m := (p.2 - q.2) / (p.1 - q.1)
        let b := q.2 - m * q.1
        have mpos : 0 < m := div_pos (sub_pos.mpr hqp.2) (sub_pos.mpr hqp.1)
        have atQ : m * q.1 + b = q.2 := by dsimp [b]; ring
        have atP : m * p.1 + b = p.2 := by
          calc
            m * p.1 + b = m * (p.1 - q.1) + q.2 := by dsimp [b]; ring
            _ = p.2 := by
              dsimp [m]
              rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hqp.1)), sub_add_cancel]
        let f (x : ℝ) := if x ≤ q.1 then g x else m * x + b
        have affineMono : StrictMono (fun x : ℝ => m * x + b) :=
          fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy mpos) b
        refine ⟨f, ?_, ?_, ?_, insert (m, b) S, ?_⟩
        · intro x y hxy
          by_cases hy : y ≤ q.1
          · simpa only [f, if_pos hy, if_pos (hxy.le.trans hy)] using hg hxy
          · by_cases hx : x ≤ q.1
            · simp only [f, if_pos hx, if_neg hy]
              calc
                g x ≤ g q.1 := hg.monotone hx
                _ = m * q.1 + b := (old q hq).trans atQ.symm
                _ < m * y + b := affineMono (lt_of_not_ge hy)
            · simpa only [f, if_neg hx, if_neg hy] using affineMono hxy
        · intro y
          by_cases hy : y ≤ q.2
          · obtain ⟨x, rfl⟩ := onto y
            have hx : x ≤ q.1 := by
              apply hg.le_iff_le.mp
              rwa [old q hq]
            exact ⟨x, by simp only [f, if_pos hx]⟩
          · let x := (y - b) / m
            have value : m * x + b = y := by
              simp only [x]
              rw [mul_comm m, div_mul_cancel₀ _ (ne_of_gt mpos), sub_add_cancel]
            have hx : q.1 < x := by
              apply affineMono.lt_iff_lt.mp
              rw [atQ, value]
              exact lt_of_not_ge hy
            exact ⟨x, by simpa only [f, if_neg (not_le_of_gt hx)] using value⟩
        · intro r hr
          by_cases heq : r = p
          · subst r
            simpa only [f, if_neg (not_le_of_gt hqp.1)] using atP
          · have hr' : r ∈ A := Finset.mem_erase.mpr ⟨heq, hr⟩
            simpa only [f, if_pos (previousMax r hr')] using old r hr'
        · intro x
          by_cases hx : x ≤ q.1
          · obtain ⟨r, hr, pos, value⟩ := pieces x
            exact ⟨r, Finset.mem_insert_of_mem hr, pos, by simpa only [f, if_pos hx] using value⟩
          · exact ⟨(m, b), Finset.mem_insert_self _ _, mpos, by simp only [f, if_neg hx]⟩
      · apply translate P (p.2 - p.1)
        intro r hr
        have eq : r = p := by
          by_contra ne
          exact previous ⟨r, Finset.mem_erase.mpr ⟨ne, hr⟩⟩
        subst r
        exact add_sub_cancel p.1 p.2
    · exact translate P 0 (fun p hp => (nonempty ⟨p, hp⟩).elim)

end Lax610153Proofs
