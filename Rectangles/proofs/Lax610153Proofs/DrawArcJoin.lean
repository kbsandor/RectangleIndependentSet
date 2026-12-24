import Lax610153.Drawing
import Lax610153Proofs.ShortcutEnds
import Lax610153Proofs.ArcBasics

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.DiskCuts Lax610153.Shortcuts
open Lax610153.Drawing Lax610153.Detours
open scoped Classical

private theorem draw_related_trans {n : ℕ} {R : Fin n → Box ℕ} {V : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) {x y z : Point}
    (xy : related (fresh V Q P) Q x y) (yz : related (fresh V Q P) Q y z) :
    related (fresh V Q P) Q x z :=
  related_trans h (Finset.filter_subset _ _) xy yz

/-- Join consecutive drawings by an arc in the shared shortcut class.
The source classes certify that the three pieces intersect only where
they are joined. -/
theorem draw_arc_join {n : ℕ} {R : Fin n → Box ℕ} {V X U D H E : Family n}
    {F P K J M Z : Region} {Q : Fin n → Box ℝ} {p q r s : Point} {a b : ℕ}
    (h : ShellFamily R V F Q)
    (left : Draw P V X Q U D p q a (Set.uIcc p q) K)
    (right : Draw P V X Q H E r s b Z J)
    (jump : related (fresh V Q P) Q q r)
    (only : ∀ z ∈ Set.uIcc p q, ∀ w ∈ Z, related (fresh V Q P) Q z w → z = q ∧ w = r)
    (aM : arc q r 4 M) (classM : ∀ z ∈ M, related (fresh V Q P) Q q z) :
    arc p s (a+4+b) (K ∪ M ∪ J) := by
  have front := arc_join left.path aM (fun z hK hM => left.right z hK (classM z hM))
  apply arc_join front right.path
  intro z hz hJ
  rcases hz with hK | hM
  · obtain ⟨x,hx,closeX⟩ := left.near hK
    obtain ⟨y,hy,closeY⟩ := right.near hJ
    have same := (only x hx y hy (draw_related_trans h (related_symm closeX) closeY)).2
    exact right.left z hJ (same ▸ related_symm closeY)
  · exact right.left z hJ (draw_related_trans h (related_symm jump) (classM z hM))

/-- Each outer class has a single contact with the joined drawing. -/
theorem draw_extremes {n : ℕ} {R : Fin n → Box ℕ} {V X U D H E : Family n}
    {F P K J M Z : Region} {Q : Fin n → Box ℝ} {p q r s : Point} {a b : ℕ}
    (h : ShellFamily R V F Q)
    (left : Draw P V X Q U D p q a (Set.uIcc p q) K)
    (right : Draw P V X Q H E r s b Z J)
    (jump : related (fresh V Q P) Q q r)
    (only : ∀ z ∈ Set.uIcc p q, ∀ w ∈ Z, related (fresh V Q P) Q z w → z = q ∧ w = r)
    (_aM : arc q r 4 M) (classM : ∀ z ∈ M, related (fresh V Q P) Q q z)
    (inZ : s ∈ Z) (ne : ¬ related (fresh V Q P) Q p q)
    (other : ¬ related (fresh V Q P) Q r s) :
    (∀ z ∈ K ∪ M ∪ J, related (fresh V Q P) Q p z → z = p) ∧
    (∀ z ∈ K ∪ M ∪ J, related (fresh V Q P) Q s z → z = s) := by
  constructor
  · rintro z ((hK | hM) | hJ) pz
    · exact left.left z hK pz
    · exact (ne (draw_related_trans h pz (related_symm (classM z hM)))).elim
    · obtain ⟨w,hw,zw⟩ := right.near hJ
      have same := (only p Set.left_mem_uIcc w hw (draw_related_trans h pz zw)).1
      exact (ne (Or.inl same)).elim
  · rintro z ((hK | hM) | hJ) sz
    · obtain ⟨w,hw,zw⟩ := left.near hK
      have same := (only w hw s inZ (draw_related_trans h (related_symm zw) (related_symm sz))).2
      exact (other (Or.inl same.symm)).elim
    · have rz := draw_related_trans h (related_symm jump) (classM z hM)
      exact (other (draw_related_trans h rz (related_symm sz))).elim
    · exact right.right z hJ sz

end Lax610153Proofs
