import Lax610153.Detours
import Lax610153Proofs.FirstShortcut
import Lax610153Proofs.ShortcutEnds

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Shells Lax610153.Guides Lax610153.DiskCuts Lax610153.LinkChains
open Lax610153.Shortcuts Lax610153.Detours
open scoped Classical

private theorem closed_box (Q : Box ℝ) : IsClosed (boxSet Q) :=
  isClosed_Icc.prod isClosed_Icc

/-- Detouring along the chosen fresh perimeters preserves contact with
every traversed shell. Points introduced by the detours lie in the
fresh-shell hull and cannot be marked. -/
theorem protected_contacts {n : ℕ} {R : Fin n → Box ℕ} {V D : Family n}
    {F P K : Region} {Q : Fin n → Box ℝ} {p q : Point}
    (h : ShellFamily R V F Q) (axis : aligned p q)
    (new : through V Q p q ⊆ fresh V Q P) (sub : D ⊆ through V Q p q)
    (det : protects D Q p q K) :
    K ⊆ hull (fresh V Q P) Q (Set.uIcc p q) ∧
      (∀ z ∈ K, z ∈ marked P V Q → z ∈ Set.uIcc p q) ∧
      (∀ i ∈ through V Q p q, (K ∩ boxSet (Q i)).Nonempty) ∧
      (∀ z ∈ K, z ∉ Set.uIcc p q → ∃ i ∈ D, z ∈ frontier (boxSet (Q i))) := by
  classical
  have off : ∀ z ∈ K, z ∉ Set.uIcc p q → ∃ i ∈ D, z ∈ frontier (boxSet (Q i)) := by
    intro z hz away
    obtain ⟨i,hi,front⟩ := Set.mem_iUnion₂.mp ((det.1 hz).resolve_left away)
    exact ⟨i,hi,front⟩
  have inside : K ⊆ hull (fresh V Q P) Q (Set.uIcc p q) := by
    intro z hz
    by_cases on : z ∈ Set.uIcc p q
    · exact ⟨z,on,Or.inl rfl⟩
    · obtain ⟨i,hi,boundary⟩ := off z hz on
      have inBox : z ∈ boxSet (Q i) := (closed_box _).closure_eq ▸ boundary.1
      obtain ⟨y,hy,yi⟩ := (Finset.mem_filter.mp (sub hi)).2.1
      exact ⟨y,hy,Or.inr ⟨i,new (sub hi),inBox,yi⟩⟩
  refine ⟨inside,?_,?_,off⟩
  · intro z hz mark
    obtain ⟨w,hw,same⟩ := inside hz
    exact (related_marked h mark same).symm ▸ hw
  · intro i hi
    obtain ⟨iV,⟨y,hy,yi⟩,notStart,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨v,hv,vi,_,notInner⟩ :=
      first_link_contact (closed_box _) (axis_interval axis Set.left_mem_uIcc hy).1 notStart yi
    have on : v ∈ Set.uIcc p q := Set.uIcc_subset_uIcc Set.left_mem_uIcc hy hv
    have out (j : Fin n) (hj : j ∈ D) : v ∉ interior (boxSet (Q j)) := by
      by_cases same : j = i
      · exact same.symm ▸ notInner
      · exact fun inside => Set.disjoint_left.mp
          (h.separate (Finset.mem_filter.mp (sub hj)).1 iV same) (interior_subset inside) vi
    exact ⟨v,det.2.2 v on out,vi⟩

/-- The endpoints are retained because no protected through-shell
contains either endpoint. -/
theorem protected_contains_ends {n : ℕ} {V D : Family n} {K : Region}
    {Q : Fin n → Box ℝ} {p q : Point} (sub : D ⊆ through V Q p q)
    (det : protects D Q p q K) : p ∈ K ∧ q ∈ K := by
  classical
  refine ⟨det.2.2 p Set.left_mem_uIcc ?_,det.2.2 q Set.right_mem_uIcc ?_⟩
  · exact fun i hi hp => (Finset.mem_filter.mp (sub hi)).2.2.1 (interior_subset hp)
  · exact fun i hi hq => (Finset.mem_filter.mp (sub hi)).2.2.2 (interior_subset hq)

/-- A protected detour introduces no additional contact in either
endpoint's fresh-shell class. -/
theorem protected_ends {n : ℕ} {R : Fin n → Box ℕ} {V D : Family n}
    {F P K : Region} {Q : Fin n → Box ℝ} {p q : Point}
    (h : ShellFamily R V F Q) (axis : aligned p q)
    (new : through V Q p q ⊆ fresh V Q P) (sub : D ⊆ through V Q p q)
    (det : protects D Q p q K) (ends : tight (fresh V Q P) Q p q) :
    (∀ z ∈ K, related (fresh V Q P) Q p z → z = p) ∧
      (∀ z ∈ K, related (fresh V Q P) Q q z → z = q) := by
  classical
  have off := (protected_contacts h axis new sub det).2.2.2
  have on {x z : Point} (hx : x ∈ Set.uIcc p q)
      (avoid : ∀ i ∈ D, x ∉ boxSet (Q i)) (hz : z ∈ K)
      (same : related (fresh V Q P) Q x z) : z ∈ Set.uIcc p q := by
    by_contra notOn
    rcases same with rfl | ⟨i,hi,xi,zi⟩
    · exact notOn hx
    obtain ⟨j,hj,surface⟩ := off z hz notOn
    have zj : z ∈ boxSet (Q j) := (closed_box _).closure_eq ▸ surface.1
    have eq : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp
        (h.separate (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp (sub hj)).1 ne) zi zj
    exact avoid j hj (eq ▸ xi)
  refine ⟨?_,?_⟩
  · intro z hz same
    have keep := on Set.left_mem_uIcc (fun i hi => (Finset.mem_filter.mp (sub hi)).2.2.1) hz same
    exact ends.2.1 z keep same
  · intro z hz same
    have keep := on Set.right_mem_uIcc (fun i hi => (Finset.mem_filter.mp (sub hi)).2.2.2) hz same
    exact ends.2.2.1 z keep same

end Lax610153Proofs
