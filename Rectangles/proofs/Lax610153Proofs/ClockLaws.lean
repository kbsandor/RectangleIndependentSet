import Lax610153.Schedules
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.Ring

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Extensions Lax610153.Sectors
open Lax610153.Shapes Lax610153.Sweeps Lax610153.Patterns Lax610153.Schedules

theorem clock_comp {f g : ℝ → ℝ} (hf : Clock f) (hg : Clock g) :
    Clock (fun t => g (f t)) := by
  refine ⟨hg.bij.comp hf.bij, ?_, hg.cont.comp hf.cont, ?_⟩
  · rcases hf.mono with incF | decF <;> rcases hg.mono with incG | decG
    · exact Or.inl (incG.comp incF)
    · exact Or.inr (decG.comp_strictMono incF)
    · exact Or.inr (incG.comp_strictAnti decF)
    · exact Or.inl (decG.comp decF)
  · classical
    obtain ⟨S, fs⟩ := hf.affine
    obtain ⟨T, gs⟩ := hg.affine
    let join (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
      (q.2.1 * q.1.1, q.2.1 * q.1.2 + q.2.2)
    refine ⟨(S ×ˢ T).image join, fun t => ?_⟩
    obtain ⟨p, hp, pm, ft⟩ := fs t
    obtain ⟨q, hq, qm, gt⟩ := gs (f t)
    refine ⟨join (p, q), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hp, hq⟩),
      mul_ne_zero qm pm, ?_⟩
    change g (f t) = (q.1 * p.1) * t + (q.1 * p.2 + q.2)
    rw [gt, ft]
    ring

theorem clock_inv {f : ℝ → ℝ} (hf : Clock f) : Clock (Function.invFun f) := by
  have right := Function.rightInverse_invFun hf.bij.2
  have left := Function.leftInverse_invFun hf.bij.1
  have onto := left.surjective
  have order : StrictMono (Function.invFun f) ∨ StrictAnti (Function.invFun f) := by
    rcases hf.mono with inc | dec
    · left
      intro a b lt
      apply inc.lt_iff_lt.mp
      rwa [right a, right b]
    · right
      intro a b lt
      apply dec.lt_iff_gt.mp
      rwa [right a, right b]
  refine ⟨⟨right.injective, onto⟩, order, ?_, ?_⟩
  · rcases order with inc | dec
    · exact inc.monotone.continuous_of_surjective onto
    · have rising : StrictMono (fun t => -Function.invFun f t) := fun _ _ lt => neg_lt_neg (dec lt)
      have surj : Function.Surjective (fun t => -Function.invFun f t) := by
        intro y
        obtain ⟨t, ht⟩ := onto (-y)
        exact ⟨t, by simp [ht]⟩
      have twice : Continuous (fun t => -(-Function.invFun f t)) :=
        (rising.monotone.continuous_of_surjective surj).neg
      simpa only [neg_neg] using twice
  · classical
    obtain ⟨S, fs⟩ := hf.affine
    let invert (p : ℝ × ℝ) : ℝ × ℝ := (p.1⁻¹, -(p.1⁻¹ * p.2))
    refine ⟨S.image invert, fun t => ?_⟩
    obtain ⟨p, hp, nonzero, eq⟩ := fs (Function.invFun f t)
    refine ⟨invert p, Finset.mem_image_of_mem _ hp, inv_ne_zero nonzero, ?_⟩
    change Function.invFun f t = p.1⁻¹ * t + -(p.1⁻¹ * p.2)
    have substituted := (right t).symm.trans eq
    symm
    calc
      p.1⁻¹ * t + -(p.1⁻¹ * p.2) =
          p.1⁻¹ * (p.1 * Function.invFun f t + p.2) + -(p.1⁻¹ * p.2) :=
        congrArg (fun x => p.1⁻¹ * x + -(p.1⁻¹ * p.2)) substituted
      _ = (p.1⁻¹ * p.1) * Function.invFun f t := by ring
      _ = Function.invFun f t := by rw [inv_mul_cancel₀ nonzero, one_mul]

private theorem affine_clock (m b : ℝ) (hn : m ≠ 0) : Clock (fun x => m * x + b) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, (continuous_const.mul continuous_id).add continuous_const,
    ⟨{(m, b)}, fun x => ⟨(m, b), Finset.mem_singleton_self _, hn, rfl⟩⟩⟩
  · intro x y eq
    exact mul_left_cancel₀ hn (add_right_cancel eq)
  · intro y
    refine ⟨(y - b) / m, ?_⟩
    change m * ((y - b) / m) + b = y
    rw [mul_comm m, div_mul_cancel₀ _ hn, sub_add_cancel]
  · rcases hn.lt_or_gt with neg | pos
    · right
      intro x y xy
      exact (add_lt_add_iff_right b).mpr (mul_lt_mul_of_neg_left xy neg)
    · left
      intro x y xy
      exact (add_lt_add_iff_right b).mpr (mul_lt_mul_of_pos_left xy pos)

theorem id_clock : Clock id := by
  change Clock (fun x : ℝ => x)
  simpa using affine_clock 1 0 one_ne_zero

private theorem relative_clock (o : ℝ) (a : Bool) : Clock (rel o a) := by
  cases a
  · have eq : rel o false = fun x => (-1) * x + o := by
      funext x
      simp [rel, sub_eq_add_neg, add_comm]
    rw [eq]
    exact affine_clock (-1) o (neg_ne_zero.mpr one_ne_zero)
  · have eq : rel o true = fun x => 1 * x + (-o) := by
      funext x
      simp [rel, sub_eq_add_neg]
    rw [eq]
    exact affine_clock 1 (-o) one_ne_zero

theorem clock_law (o : Point) (a : Dir) (f : ℝ ≃o ℝ) (hf : formulas f) (i : Rod) :
    Clock (clock o a f i) := by
  have main : Clock (⇑f) := ⟨f.bijective, Or.inl f.strictMono, f.continuous, hf⟩
  have inv : Function.invFun (⇑f) = ⇑f.symm :=
    Function.invFun_eq_of_injective_of_rightInverse f.injective f.apply_symm_apply
  have eventClock (v : Bool) : Clock (event f v) := by
    cases v
    · change Clock (⇑f.symm)
      rw [← inv]
      exact clock_inv main
    · exact id_clock
  exact clock_comp
    (f := rel (coord o (!i.bar.vertical)) (sign a (!i.bar.vertical)))
    (g := event f (!i.bar.vertical))
    (relative_clock _ _) (eventClock _)

end Lax610153Proofs
