import Lax610153.Returns

namespace Lax610153Proofs
open Lax610153.Returns

theorem orbit_order {h : ℝ ≃o ℝ} {z : ℝ} {I : ℤ → Set ℝ} (o : Orbit h z I)
    {x y u : ℝ} {i j k : ℤ} (hx : x ∈ I i) (hy : y ∈ I j) (hu : u ∈ I k)
    (a : x ≤ y) (b : y ≤ u) :
    (i ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ i) := by
  obtain ⟨f, _, _, ⟨inc, ends⟩ | ⟨dec, ends⟩⟩ := o.ends
  · have ordered {p q : ℤ} {v w : ℝ} (hv : v ∈ I p) (hw : w ∈ I q) (vw : v ≤ w) :
        p ≤ q := by
      rw [ends] at hv hw
      apply le_of_not_gt
      intro qp
      have next : q + 1 ≤ p := by omega
      exact (hw.2.trans_le (inc.monotone next)).not_ge (hv.1.trans vw)
    exact Or.inl ⟨ordered hx hy a, ordered hy hu b⟩
  · have ordered {p q : ℤ} {v w : ℝ} (hv : v ∈ I p) (hw : w ∈ I q) (vw : v ≤ w) :
        q ≤ p := by
      rw [ends] at hv hw
      apply le_of_not_gt
      intro pq
      have next : p + 1 ≤ q := by omega
      exact (hv.1.trans_le vw).not_ge (hw.2.trans (dec.antitone next))
    exact Or.inr ⟨ordered hy hu b, ordered hx hy a⟩

theorem orbit_group {i j k : ℤ} {s : ℕ} (hs : 0 < s) (r : Fin s)
    (ord : (i ≤ j ∧ j ≤ k) ∨ (k ≤ j ∧ j ≤ i))
    (eq : (i - r.val) / (s : ℤ) = (k - r.val) / (s : ℤ)) :
    (j - r.val) / (s : ℤ) = (i - r.val) / (s : ℤ) := by
  have positive : 0 < (s : ℤ) := Int.natCast_pos.mpr hs
  have mono : Monotone (fun x : ℤ => (x - r.val) / (s : ℤ)) := by
    intro x y xy
    exact Int.ediv_le_ediv positive (sub_le_sub_right xy _)
  rcases ord with ⟨ij, jk⟩ | ⟨kj, ji⟩
  · exact le_antisymm ((mono jk).trans eq.ge) (mono ij)
  · exact le_antisymm (mono ji) (eq.le.trans (mono kj))

end Lax610153Proofs
