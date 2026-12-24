import Lax610153Proofs.FreshChild
import Lax610153Proofs.FreshPotential
import Lax610153Proofs.PassageCharge
import Lax610153Proofs.ShellAllowance
import Lax610153Proofs.Isolation
import Lax610153Proofs.BoxDisk
import Lax610153Proofs.CorrectionCost

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.ShellWindows Lax610153.AxisWindows Lax610153.PreparedShells
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
variable {h : ShellFamily R V F Q} {w : Fin n → ℚ} {ρ : ℚ} {budget t : ℕ}
variable {k : Fin n → ℤ} {b : Fin n → Bool} {T E U : Family n} {s : Segment}

open Lax610153.DiskCuts Lax610153.Dissection
variable {P : Region} {X D : Family n} {W cap B r : ℕ}

theorem disk_descent {K : Region} {Y : Family n} (sub : Y ⊆ X)
    (size : sides K ≤ cap) (lt : Y ≠ X ∨ sides K < sides P) :
    Y.card * (cap+1) + sides K < X.card * (cap+1) + sides P := by
  rcases lt with diff | less
  · have count := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,diff⟩)
    have h := Nat.mul_le_mul_right (cap+1) (Nat.succ_le_of_lt count)
    rw [Nat.succ_mul] at h
    omega
  have h := Nat.mul_le_mul_right (cap+1) (Finset.card_le_card sub)
  omega

private theorem disk_leaf (disk : IsDisk P) (cost : sides P ≤ W)
    (small : X.card ≤ 1) (contained : X ⊆ inside R P) (V : Family n) (Q : Fin n → Box ℝ)
    (w g : Fin n → ℚ) (ng : ∀ i, 0 ≤ g i) :
    ∃ Z ⊆ X, Isolates R W P Z ∧
      (∑ i ∈ X, w i) ≤ (∑ i ∈ Z, w i) + ∑ i ∈ fresh V Q P, g i :=
  ⟨X,Finset.Subset.refl _,.leaf P X disk cost small contained,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ng i)⟩

/-- Local geometric cuts imply a terminating recursion with explicit
charges. The potential is restricted to fresh shells at each disk.
Neither single charging nor a global schedule is assumed. -/
theorem disk_recursion (rect : ∀ i, proper (R i)) (fr : IsFrame R F)
    (p : Prepared h w ρ budget t k b T E) (nn : ∀ i, 0 ≤ w i)
    (hr : 0 < r) (cuts : LocalCuts h b T B (100*B*t*r) W) :
    ∃ Z ⊆ V, Isolates R W F Z ∧
      (∑ i ∈ V, w i) ≤ (∑ i ∈ Z, w i) + ∑ i ∈ V, allowance w E r i := by
  obtain ⟨cap,init,limit,make⟩ := cuts
  let g := allowance w E r
  have ng : ∀ i, 0 ≤ g i := allowance_nn w E r nn
  have go (m : ℕ) (P : Region) (X : Family n)
      (index : X.card * (cap+1) + sides P = m)
      (disk : IsDisk P) (inF : P ⊆ F) (size : sides P ≤ cap)
      (sub : X ⊆ V) (fits : ∀ i ∈ X, boxSet (Q i) ⊆ P) (all : fresh V Q P ⊆ X) :
      ∃ Z ⊆ X, Isolates R W P Z ∧
        (∑ i ∈ X, w i) ≤ (∑ i ∈ Z, w i) + ∑ i ∈ fresh V Q P, g i := by
    induction m using Nat.strong_induction_on generalizing P X with
    | h m ih =>
      by_cases small : X.card ≤ 1
      · apply disk_leaf disk (size.trans limit) small _ V Q w g ng
        exact fun i hi => (mem_inside R).mpr ((h.encloses i).trans (interior_mono (fits i hi)))
      obtain ⟨runs,U,disj,cover,few,freshU,cross,cut⟩ :=
        make P X disk inF size sub fits all (by omega)
      obtain ⟨D,inU,count,_,cost⟩ := passage_charge p r hr B runs disj cover few cross
      obtain ⟨J,Y,part⟩ := cut D inU count
      obtain ⟨once,child⟩ := fresh_child h rect part all
      have below (K : Region) (hk : K ∈ J) :
          ∃ Z ⊆ Y K, Isolates R W K Z ∧
            (∑ i ∈ Y K, w i) ≤ (∑ i ∈ Z, w i) + ∑ i ∈ fresh V Q K, g i := by
        rcases part.next K hk with ⟨few,within⟩ | ⟨encl,lim,dec⟩
        · have costK : sides K ≤ W :=
            (Finset.single_le_sum (f := sides) (fun _ _ => Nat.zero_le _) hk).trans
              ((Nat.le_add_left _ _).trans part.cost)
          exact disk_leaf (part.disks K hk) costK few within V Q w g ng
        have sm := disk_descent (part.current K hk) lim dec
        rw [index] at sm
        exact ih _ sm K (Y K) rfl (part.disks K hk) ((part.sub K hk).trans inF)
          lim ((part.current K hk).trans sub) encl (child K hk).2
      choose! Z zs trees paid using below
      have separate : (J : Set Region).PairwiseDisjoint Z := by
        intro K hk L hl ne
        exact (inside_compatible R rect (part.apart hk hl ne)).1.mono
          (isolation_independent R W rect (trees K hk)).1
          (isolation_independent R W rect (trees L hl)).1
      have amount : ∑ i ∈ U \ D, w i ≤ ∑ i ∈ U, g i := by
        rw [show g = allowance w E r from rfl, allowance_sum]
        exact cost
      exact ⟨J.biUnion Z,Finset.biUnion_subset.mpr (fun K hk => (zs K hk).trans (part.current K hk)),
        .split P J Z disk part.ne part.sub part.cover part.apart part.cost trees,
        fresh_potential J Y Z (fresh V Q) X (fresh V Q P) U D w g nn ng part.survive amount
          (fun K hk => (child K hk).1) freshU once separate paid⟩
  obtain ⟨A,sz,eq⟩ := fr.1
  have disk : IsDisk F := eq.symm ▸ box_disk sz
  have base : sides F ≤ cap := by rw [eq]; exact (box_sides_le_eight _).trans init
  have same : fresh V Q F = V := Finset.filter_true_of_mem fun i _ => h.inside i
  have start := go _ F V rfl disk Set.Subset.rfl base (Finset.Subset.refl _)
    (fun i _ => (h.inside i).trans interior_subset) same.subset
  rwa [same] at start

end Lax610153Proofs
