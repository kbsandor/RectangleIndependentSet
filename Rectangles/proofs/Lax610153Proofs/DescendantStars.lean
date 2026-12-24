import Lax610153.GridCotree
import Lax610153Proofs.GridIncidence
import Lax610153Proofs.GridCount
import Lax610153Proofs.StarCycle
import Lax610153Proofs.OuterBand

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.TriangleGrid Lax610153.GridCotree
variable {a b : ℤ}

theorem link_incident {e : Link} {p : Site} (he : e ∈ links a b)
    (hit : e.1 = p ∨ otherEnd e = p) :
    p ∈ vertices (firstFace e) ∧ p ∈ vertices (secondFace e) := by
  obtain ⟨_,_,u,v,w,x⟩ := link_faces he
  rcases hit with rfl | rfl
  · exact ⟨u,v⟩
  · exact ⟨w,x⟩

theorem neighbors_share_face {p q : Site} (hp : p ∈ board a b) (hq : q ∈ board a b)
    (hn : neighbor p q) :
    ∃ t ∈ faces a b, p ∈ vertices t ∧ q ∈ vertices t := by
  obtain ⟨he,ends⟩ := side_link hp hq hn
  refine ⟨_,(link_faces he).1, (link_incident he ?_).1,(link_incident he ?_).1⟩
  · exact ends.imp And.left And.right
  · exact ends.symm.imp And.left And.right

private theorem removed_inside (R : CellTree a b) {e : Link}
    (h : e ∈ removed R) (h' : e ≠ seam) :
    e.1 ∈ board a b ∧ otherEnd e ∈ board a b := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp h).resolve_left h')
  obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨hp,hn,_⟩ := R.step _ hq ne
  rcases (side_link hq hp hn).2 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
  · exact ⟨hq,hp⟩
  · exact ⟨hp,hq⟩

variable (ha : 0 < a) (hb : 0 < b) (R : CellTree a b) (S : Site → Prop) (c : Triangle → Prop)
    (cut : ∀ e ∈ retained R, sees a b S (firstFace e) → sees a b S (secondFace e) →
      (c (firstFace e) ↔ c (secondFace e)))

include ha hb cut in
theorem exterior_agrees (s : S (1,1)) :
    ∀ t ∈ faces a b, outside a b t → (c t ↔ c ((0,0),false)) := by
  apply outer_band ha hb c
  intro e he ne off
  have keeps : e ∈ retained R := by
    refine Finset.mem_sdiff.mpr ⟨he,fun h => ?_⟩
    exact off.elim (fun f => f (removed_inside R h ne).1)
      (fun f => f (removed_inside R h ne).2)
  obtain ⟨_,_,u,v,w,x⟩ := link_faces he
  have visible {t : Triangle} {p : Site} (h : p ∈ vertices t) (ho : p ∉ board a b) :
      sees a b S t := ⟨p,h,by simpa [anchor,ho] using s⟩
  rcases off with off | off
  · exact cut _ keeps (visible u off) (visible v off)
  · exact cut _ keeps (visible w off) (visible x off)

include ha hb cut in
/-- Induct from the leaves. A crossing to a child can be bypassed
using that child's star. At the root there is no parent crossing.
The opened exterior band supplies the bypass for the extra seam. -/
theorem descendant_stars
    (down : ∀ q ∈ board a b, q ≠ R.root → S (R.prev q) → S q) :
    ∀ p ∈ board a b, S p →
      ∀ t ∈ faces a b, p ∈ vertices t → ∀ u ∈ faces a b, p ∈ vertices u → (c t ↔ c u) := by
  let good (p : Site) := ∀ t ∈ faces a b, p ∈ vertices t →
      ∀ u ∈ faces a b, p ∈ vertices u → (c t ↔ c u)
  intro p hp sp
  change good p
  by_contra bad
  let U := (board a b).filter fun q => S q ∧ ¬ good q
  have mem : p ∈ U := Finset.mem_filter.mpr ⟨hp,sp,bad⟩
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image U R.ht ⟨p,mem⟩
  obtain ⟨xin,sx,fail⟩ := Finset.mem_filter.mp hx
  apply fail
  apply star_cycle xin c (sideLink x (R.prev x))
  intro e he ne hit
  obtain ⟨ft,st,_⟩ := link_faces he
  obtain ⟨xf,xs⟩ := link_incident he hit
  by_cases rm : e ∈ removed R
  · rcases Finset.mem_insert.mp rm with rfl | h
    · obtain ⟨_,off,last⟩ := seam_link ha hb
      have h1 : x = (1,1) := by
        rcases hit with eq | eq
        · exact (off (eq.symm ▸ xin)).elim
        · exact eq.symm.trans last
      have same := exterior_agrees ha hb R S c cut (h1 ▸ sx)
      obtain ⟨_,_,l,r,_⟩ := link_faces he
      exact (same _ ft ((outside_iff ft).mpr ⟨_,l,off⟩)).trans
        (same _ st ((outside_iff st).mpr ⟨_,r,off⟩)).symm
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨yroot,yin⟩ := Finset.mem_erase.mp hy
    obtain ⟨par,adj,lt⟩ := R.step _ yin yroot
    have diff : y ≠ x := fun eq => ne (eq ▸ rfl)
    have ends := (side_link yin par adj).2
    have incident := link_incident he (ends.imp And.left And.right)
    have yx : R.prev y = x := by
      rcases ends with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [u,v] at hit
      · exact hit.resolve_left diff
      · exact hit.resolve_right diff
    have sy := down y yin yroot (yx.symm ▸ sx)
    have gy : good y := by
      by_contra ng
      have le := maximal y (Finset.mem_filter.mpr ⟨yin,sy,ng⟩)
      rw [yx] at lt
      exact (not_lt_of_ge le) lt
    exact gy _ ft incident.1 _ st incident.2
  · have vis : S (anchor a b x) := by simpa [anchor,xin] using sx
    exact cut e (Finset.mem_sdiff.mpr ⟨he,rm⟩) ⟨_,xf,vis⟩ ⟨_,xs,vis⟩

end Lax610153Proofs
