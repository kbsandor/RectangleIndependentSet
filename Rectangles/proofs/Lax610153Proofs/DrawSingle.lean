import Lax610153.Drawing
import Lax610153Proofs.SourcePassage
import Lax610153Proofs.ProtectedContacts

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Shells Lax610153.PreparedShells
open Lax610153.LinkChains Lax610153.GridNetwork Lax610153.Guides
open Lax610153.DiskCuts Lax610153.Shortcuts Lax610153.Detours Lax610153.Drawing
open scoped Classical

private theorem on_closed_shell {B : Box ℝ} {z : Point}
    (rim : z ∈ frontier (boxSet B)) : z ∈ boxSet B := by
  have closed : IsClosed (boxSet B) := isClosed_Icc.prod isClosed_Icc
  exact closed.closure_eq ▸ rim.1

/-- A protected detour of one source link stays inside the region,
preserves its charged contacts, and avoids every shell that must survive. -/
theorem draw_single {n : ℕ} {R : Fin n → Box ℕ} {V X D : Family n}
    {F P K : Region} {Q : Fin n → Box ℝ} {l m : ℕ} {x : ℕ → Point} {p q : Point}
    (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n) (sub : X ⊆ V)
    (path : boundedWalk (fun i => central (Q i) (h.size i) (b i)) T P (marked P V Q) l x)
    (start : x 0 ∈ freePart P X Q ∩ marked P V Q)
    (finish : x l ∈ freePart P X Q ∩ marked P V Q)
    (link : sourceLink l x p q) (ends : tight (fresh V Q P) Q p q)
    (protect : D ⊆ through V Q p q) (geom : arc p q m K) (det : protects D Q p q K) :
    Draw P V X Q (through V Q p q) D p q m (Set.uIcc p q) K := by
  obtain ⟨axis,room,markedEnds,freshThrough,_⟩ :=
    source_passage h b T path start.2 finish.2 link ends
  obtain ⟨near,marks,hit,off⟩ := protected_contacts h axis freshThrough protect det
  obtain ⟨left,right⟩ := protected_ends h axis freshThrough protect det ends
  refine ⟨geom,?_,near,marks,left,right,?_,hit⟩
  · intro z hz
    by_cases on : z ∈ Set.uIcc p q
    · exact room on
    obtain ⟨i,hi,rim⟩ := off z hz on
    have freshI := (Finset.mem_filter.mp (freshThrough (protect hi))).2
    exact interior_subset (freshI (on_closed_shell rim))
  · intro i hi
    obtain ⟨inX,noLoss⟩ := Finset.mem_sdiff.mp hi
    by_cases saved : i ∈ D
    · exact det.2.1 i saved
    have iV := sub inX
    have noThrough : i ∉ through V Q p q := fun inU =>
      noLoss (Finset.mem_sdiff.mpr ⟨inU,saved⟩)
    apply Set.disjoint_left.mpr
    intro z hz inner
    have inBox := interior_subset inner
    by_cases on : z ∈ Set.uIcc p q
    · by_cases iFresh : i ∈ fresh V Q P
      · have endpoint : p ∈ boxSet (Q i) ∨ q ∈ boxSet (Q i) := by
          by_contra! clear
          exact noThrough (Finset.mem_filter.mpr ⟨iV,⟨z,on,inBox⟩,clear.1,clear.2⟩)
        obtain ⟨pOut,qOut⟩ := ends.2.2.2 i iFresh
        rcases endpoint with ip | iq
        · have eq := ends.2.1 z on (Or.inr ⟨i,iFresh,ip,inBox⟩)
          exact pOut (eq ▸ inner)
        · have eq := ends.2.2.1 z on (Or.inr ⟨i,iFresh,iq,inBox⟩)
          exact qOut (eq ▸ inner)
      · have markedZ : z ∈ marked P V Q :=
          Or.inr (Set.mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨iV,iFresh⟩,inBox⟩)
        have endFree : z ∈ freePart P X Q := by
          rcases (markedEnds z on markedZ).1 with rfl | rfl
          · exact start.1
          · exact finish.1
        exact endFree.2 (Set.mem_iUnion₂.mpr ⟨i,inX,inner⟩)
    · obtain ⟨j,hj,rim⟩ := off z hz on
      have jV := (Finset.mem_filter.mp (protect hj)).1
      have diff : i ≠ j := fun same => saved (same.symm ▸ hj)
      exact Set.disjoint_left.mp (h.separate iV jV diff) inBox (on_closed_shell rim)

end Lax610153Proofs
