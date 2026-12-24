import Lax610153Proofs.FiniteNumbering
import Lax610153Proofs.ReturnRemainder

namespace Lax610153Proofs
open Lax610153.Returns Lax610153.Trimming Lax610153.FiniteBlocks
open scoped Classical

/-- The elementary interval named by a moving coordinate is order-connected. -/
theorem moving_label_interval {h : ℝ ≃o ℝ} {n : ℝ → ℤ}
    (numbering : Numbering h n) {x : ℝ} (moves : h x ≠ x) :
    ({y ∈ component h x | n y = n x} : Set ℝ).OrdConnected := by
  obtain ⟨v,hv,K,orbit,name⟩ := numbering.intervals x moves
  have eq : ({y ∈ component h x | n y = n x} : Set ℝ) = K (n x) := by
    ext y
    change (y ∈ component h x ∧ n y = n x) ↔ y ∈ K (n x)
    constructor
    · rintro ⟨inside,eq⟩
      exact (name y inside _).mpr eq
    · intro hy
      have forward : y ∈ component h v := (orbit.whole y).mpr ⟨_,hy⟩
      have inside : y ∈ component h x := (component_same hv).symm ▸ forward
      exact ⟨inside,(name y inside _).mp hy⟩
  rw [eq]
  exact (orbit.intervals (n x)).2

/-- A finite block shift controls actual return loss, and the compatible
cyclic-strip numbering gives an elementary interval cover of the full
fringe, including points absent from the finite sample. -/
theorem finite_return_subdivision {ι : Type} {h : ℝ ≃o ℝ} {I : Set ℝ}
    (interval : I.OrdConnected) {b : ℕ} (hb : 0 < b) (A : Finset ι) (a : ι → ℝ) :
    ∃ n : ℝ → ℤ, Numbering h n ∧ ∃ r : Fin b,
      b * (A.filter fun i => h (a i) ∉ block h n b r (a i)).card ≤ A.card ∧
      ∃ J : Set (Set ℝ), J.Finite ∧ J.ncard ≤ 2*b+4 ∧
        (∀ j ∈ J, j.OrdConnected) ∧
        ∀ x ∈ I, x ∉ whole h n r I → ∃ j ∈ J, x ∈ j ∧ h x ∉ j := by
  let endpoints : Finset ℝ := {sInf I,sSup I,h (sInf I),h (sSup I)}
  let Z := endpoints ∪ A.image a ∪ A.image (fun i => h (a i))
  have sampled (i : ι) (hi : i ∈ A) : a i ∈ Z ∧ h (a i) ∈ Z :=
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  obtain ⟨cut⟩ := finite_block_shift hb h Z A a sampled
  obtain ⟨n,num,r,agrees⟩ := finite_cut_numbering cut sampled
  have filtered : (A.filter fun i => h (a i) ∉ block h n b r (a i)) = A.filter cut.drops := by
    ext i
    simp only [Finset.mem_filter]
    exact and_congr_right (agrees i)
  have loss : b * (A.filter fun i => h (a i) ∉ block h n b r (a i)).card ≤ A.card := by
    rw [filtered]
    exact cut.loss
  obtain ⟨moving,finite,size⟩ := remainder_count num hb r interval
  let fiber (q : Set ℝ × ℤ) := {y ∈ q.1 | n y = q.2}
  let E := I \ whole h n r I
  let J := fiber '' (label h n '' E)
  refine ⟨n,num,r,loss,J,finite.image _,(Set.ncard_image_le finite).trans size,?_,?_⟩
  · rintro j ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact moving_label_interval num (moving _ hx)
  · intro x inside out
    have m := moving x ⟨inside,out⟩
    refine ⟨fiber (label h n x), ⟨_,⟨x,⟨inside,out⟩,rfl⟩,rfl⟩,
      ⟨component_self.mpr m,rfl⟩, ?_⟩
    intro same
    have e : n (h x) = n x := same.2
    have next := num.next x m
    omega

end Lax610153Proofs
