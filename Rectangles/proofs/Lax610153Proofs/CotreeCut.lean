import Lax610153Proofs.DescendantStars
import Lax610153Proofs.SiteConstancy
import Lax610153Proofs.LinkConnectivity
import Lax610153Proofs.CotreeCard

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.TriangleGrid Lax610153.GridCotree
variable {a b : ℤ}

open Lax610153.LinkGraph

/-- A selected block and its selected descendants cannot be separated
by a cut in the induced graph of incident triangles. A selected cell
can always walk back to the block through its selected predecessors. -/
theorem cotree_cut {α : Type} (ha : 0 < a) (hb : 0 < b) (R : CellTree a b)
    (tag : Site → α) (z : α) (S : Site → Prop)
    (block : linked ((board a b).filter (fun p => tag p = z)))
    (full : ∀ p ∈ board a b, tag p = z → S p)
    (up : ∀ p ∈ board a b, S p → tag p ≠ z → p ≠ R.root ∧ S (R.prev p))
    (down : ∀ p ∈ board a b, p ≠ R.root → S (R.prev p) → S p)
    (c : Triangle → Prop)
    (cut : ∀ e ∈ retained R, sees a b S (firstFace e) → sees a b S (secondFace e) →
      (c (firstFace e) ↔ c (secondFace e))) :
    ∀ t ∈ faces a b, sees a b S t → ∀ u ∈ faces a b, sees a b S u → (c t ↔ c u) := by
  have stars := descendant_stars ha hb R S c cut down
  have same : ∀ p ∈ board a b, S p → ∀ q ∈ board a b, S q → (c (p,false) ↔ c (q,false)) := by
    apply site_constancy _ tag z S R.prev R.ht block full
    · intro p hp sp nz
      obtain ⟨ne,sel⟩ := up p hp sp nz
      obtain ⟨inside,adj,lt⟩ := R.step p hp ne
      exact ⟨inside,sel,lt,adj⟩
    intro p hp sp q hq sq adj
    obtain ⟨t,ht,vp,vq⟩ := neighbors_share_face hp hq adj
    exact (stars p hp sp _ (cell_face hp).1 (cell_face hp).2 _ ht vp).trans
      (stars q hq sq _ ht vq _ (cell_face hq).1 (cell_face hq).2)
  have read (t : Triangle) (ht : t ∈ faces a b) (seen : sees a b S t) :
      ∃ p ∈ board a b, S p ∧ (c t ↔ c (p,false)) := by
    obtain ⟨p,mem,hp⟩ := seen
    by_cases inside : p ∈ board a b
    · rw [anchor,if_pos inside] at hp
      exact ⟨p,inside,hp,stars p inside hp _ ht mem _ (cell_face inside).1 (cell_face inside).2⟩
    rw [anchor,if_neg inside] at hp
    have out := exterior_agrees ha hb R S c cut hp t ht ((outside_iff ht).mpr ⟨_,mem,inside⟩)
    have corner : (1,1) ∈ board a b := by simp [board]; omega
    have base : ((0,0),false) ∈ faces a b := by simp [faces,ha.le,hb.le]
    have shares : (1,1) ∈ vertices ((0,0),false) := by simp [vertices,east,north]
    exact ⟨_,corner,hp,out.trans (stars _ corner hp _ base shares _
      (cell_face corner).1 (cell_face corner).2)⟩
  intro t ht st u hu su
  obtain ⟨p,hp,sp,tp⟩ := read _ ht st
  obtain ⟨q,hq,sq,uq⟩ := read _ hu su
  exact tp.trans ((same p hp sp q hq sq).trans uq.symm)

theorem retained_valid (R : CellTree a b) :
    ∀ e ∈ retained R, firstFace e ∈ faces a b ∧ secondFace e ∈ faces a b := by
  intro e he
  obtain ⟨x,y,_⟩ := link_faces (Finset.mem_sdiff.mp he).1
  exact ⟨x,y⟩

/-- The full graph is obtained by selecting every cell. The target
block is the singleton root. There is no depth constraint on this
auxiliary cell tree. -/
theorem cotree_is_tree (ha : 0 < a) (hb : 0 < b) (R : CellTree a b) :
    (linkGraph (faces a b) (retained R) firstFace secondFace).IsTree := by
  apply link_tree _ _ _ _ (retained_valid R) ⟨_,(cell_face R.mem).1⟩ (retained_card ha hb R).le
  intro c equal t ht u hu
  have one : linked ((board a b).filter (fun p => id p = R.root)) := by
    intro U sub ne diff
    obtain ⟨p,hp⟩ := ne
    apply (diff (Finset.Subset.antisymm sub ?_)).elim
    intro q hq
    have eq : id p = id q := (Finset.mem_filter.mp (sub hp)).2.trans (Finset.mem_filter.mp hq).2.symm
    exact (show p = q from eq) ▸ hp
  have all (v : Triangle) : sees a b (fun _ => True) v := ⟨v.1,by simp [vertices],trivial⟩
  exact cotree_cut ha hb R id R.root (fun _ => True) (by convert one using 1; ext; simp) (fun _ _ _ => trivial)
    (fun _ _ _ ne => ⟨ne,trivial⟩) (fun _ _ _ _ => trivial)
    c (fun e he _ _ => equal e he) t ht (all t) u hu (all u)

end Lax610153Proofs
