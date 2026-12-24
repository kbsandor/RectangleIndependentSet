import Lax610153Proofs.ProtectUnion
import Lax610153Proofs.ProtectJoin
import Lax610153Proofs.ProtectedSplit
import Lax610153.Drawing

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree Lax610153.GridNetwork
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.Shells Lax610153.Winding
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.Guides

variable {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
  {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
open Lax610153.Shortcuts Lax610153.Detours

variable {A : Family n} {l m : ℕ} {x y : ℕ → Point} {p q : Point} {Z : Region}

/-- Split at an arbitrary protected shell which the link enters.
A mere boundary overlap needs no detour at all. The other protected
shells divide disjointly between the two shorter portions. -/
theorem protect_link (h : ShellFamily R V F Q) {D : Family n}
    (axis : aligned p q) (sub : D ⊆ through V Q p q) :
    ∃ K, arc p q (1 + 5*D.card) K ∧ protects D Q p q K := by
  suffices go : ∀ d : ℕ, ∀ {D : Family n} {p q : Point}, D.card = d → aligned p q →
      D ⊆ through V Q p q → ∃ K, arc p q (1+5*D.card) K ∧ protects D Q p q K from
    go _ rfl axis sub
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D p q count line incl
    by_cases some : ∃ i ∈ D, (Set.uIcc p q ∩ interior (boxSet (Q i))).Nonempty
    · obtain ⟨i,mem,hit⟩ := some
      obtain ⟨_,meet,a,b⟩ := Finset.mem_filter.mp (incl mem)
      obtain ⟨u,hu,v,hv,ax,bx,s,t,left,right,sep,cover⟩ := protected_split line meet a b
      have closed : IsClosed (boxSet (Q i)) := isClosed_Icc.prod isClosed_Icc
      have ui : u ∈ boxSet (Q i) := closed.closure_eq ▸ hu.1
      have vi : v ∈ boxSet (Q i) := closed.closure_eq ▸ hv.1
      obtain ⟨L,H,ls,rs,eq,li,ri,_,sum⟩ := split_family h incl mem ui vi sep cover
      obtain ⟨K,ak,lk⟩ := ih L.card (by omega) rfl ax ls
      obtain ⟨J,aj,rj⟩ := ih H.card (by omega) rfl bx rs
      obtain ⟨M,mk,am⟩ := arc_perimeter (h.size i) hu hv
      have arcAll := protect_join h incl li ri eq ls rs ui vi left right sep mk lk rj ak aj am
      refine ⟨_,arc_mono arcAll (by omega),protect_union h incl li ri eq ls rs hu hv s t
        left right sep ?_ mk lk rj⟩
      intro z hz
      rcases cover z hz with a' | b' | ⟨mid,inside⟩
      · exact Or.inl a'
      · exact Or.inr (Or.inl b')
      by_cases yes : z ∈ interior (boxSet (Q i))
      · exact Or.inr (Or.inr yes)
      rcases protected_open line hit hz inside yes u ⟨s Set.right_mem_uIcc,ui⟩
          v ⟨t Set.left_mem_uIcc,vi⟩ mid with rfl | rfl
      · exact Or.inl Set.right_mem_uIcc
      · exact Or.inr (Or.inl Set.left_mem_uIcc)
    · exact ⟨_,arc_mono (arc_straight line) (by omega),Set.subset_union_left,
        fun i hi => Set.disjoint_left.mpr (fun z hz inside => some ⟨i,hi,z,hz,inside⟩),
        fun _ hz _ => hz⟩

end Lax610153Proofs
