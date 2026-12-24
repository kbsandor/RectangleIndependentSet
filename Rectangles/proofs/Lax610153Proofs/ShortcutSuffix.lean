import Lax610153Proofs.LastShortcut
import Lax610153Proofs.ShortcutEnds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.Shells
open Lax610153.LinkChains Lax610153.Shortcuts

/-- Start at the last contact with a shortcut class, then retain the
rest of the original walk. Endpoint-class exclusion is preserved. -/
theorem shortcut_suffix {n : ℕ} {R : Fin n → Box ℕ} {V A : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (sub : A ⊆ V)
    {l : ℕ} {x : ℕ → Point} (path : axisChain P l x) {u : Point}
    (hit : u ∈ hull A Q (trace l x)) (out : ¬ related A Q u (x l))
    (endOnly : ∀ i < l, ∀ z ∈ Set.uIcc (x i) (x (i+1)),
      related A Q (x l) z → i+1=l ∧ z=x l) :
    ∃ m ≤ l, ∃ y, 0 < m ∧ y m = x l ∧ related A Q u (y 0) ∧ axisChain P m y ∧
      (∀ i < m, sourceLink l x (y i) (y (i+1))) ∧
      (∀ i < m, ∀ z ∈ Set.uIcc (y i) (y (i+1)),
        related A Q (y 0) z → i=0 ∧ z=y 0) ∧
      (∀ i < m, ∀ z ∈ Set.uIcc (y i) (y (i+1)),
        related A Q (y m) z → i+1=m ∧ z=y m) := by
  obtain ⟨i,hi,w,hw,atW,_,firstOnly,later⟩ := last_shortcut h sub path hit out
  let m := l-i
  let y (j : ℕ) := if j = 0 then w else x (i+j)
  have total : i+m=l := Nat.add_sub_of_le hi.le
  have positive : 0 < m := Nat.sub_pos_of_lt hi
  have first : y 0=w := if_pos rfl
  have next (j : ℕ) : y (j+1)=x (i+j+1) := by
    dsimp [y]
    rw [Nat.add_assoc]
  have last : y m=x l := by
    dsimp only [y]
    rw [if_neg positive.ne',total]
  have inherited (j : ℕ) (_hj : j < m) :
      aligned (y j) (y (j+1)) ∧
      Set.uIcc (y j) (y (j+1)) ⊆ Set.uIcc (x (i+j)) (x (i+j+1)) := by
    rw [next]
    by_cases zero : j = 0
    · subst j
      rw [first, Nat.add_zero]
      exact axis_interval (path i hi).1 hw Set.right_mem_uIcc
    · have head : y j = x (i+j) := if_neg zero
      rw [head]
      exact ⟨(path (i+j) (by omega)).1,Set.Subset.rfl⟩
  refine ⟨m,Nat.sub_le _ _,y,positive,last,first.symm ▸ atW,?_,?_,?_,?_⟩
  · intro j hj
    exact ⟨(inherited j hj).1,(inherited j hj).2.trans (path (i+j) (by omega)).2⟩
  · intro j hj
    exact ⟨i+j,by omega,(inherited j hj).2⟩
  · intro j hj z hz relatedZ
    have relatedU := related_trans h sub atW (first ▸ relatedZ)
    by_cases zero : j = 0
    · subst j
      rw [first, next, Nat.add_zero] at hz
      exact ⟨rfl,(firstOnly z hz relatedU).trans first.symm⟩
    · exact (later (i+j) (by omega) (by omega) z ((inherited j hj).2 hz) relatedU).elim
  · intro j hj z hz relatedZ
    have old := endOnly (i+j) (by omega) z ((inherited j hj).2 hz) (last ▸ relatedZ)
    exact ⟨by omega,old.2.trans last.symm⟩

end Lax610153Proofs
