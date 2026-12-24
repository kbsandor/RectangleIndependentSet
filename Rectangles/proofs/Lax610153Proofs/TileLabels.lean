import Lax610153.Mixed
import Lax610153Proofs.PanelResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}

theorem label_of_side (h : Diagram B D) (hist : Drawn B D E) (s : Segment)
    (sub : points s ⊆ walls B D E) : ∃! a, carries B D E s a := by
  by_cases inside : ∃ p ∈ points s, p ∈ openBox B
  · obtain ⟨i,hi,dir,line⟩ := side_carrier h hist s sub inside
    refine ⟨some i.label, ⟨inside,i,hi,rfl,dir,line⟩,?_⟩
    rintro (_ | n) hx
    · obtain ⟨p,hp,hb⟩ := inside
      exact ((hx hp).2 hb).elim
    obtain ⟨_,j,hj,rfl,dir',_⟩ := hx
    have eq : j = i := by
      by_contra ne
      apply no_parallel (h.generic j hj i hi ne) (dir'.1.trans dir.1.symm) 0 0
      simp only [along, dir.1, dir'.1, dir.2, dir'.2]
    rw [eq]
  · refine ⟨none,fun p hp => ⟨walls_in_frame h hist (sub hp),fun hb => inside ⟨p,hp,hb⟩⟩,?_⟩
    rintro (_ | n) hx
    · rfl
    · exact (inside hx.1).elim

theorem tile_labels (h : Diagram B D) (hist : Drawn B D E)
    (t : Tile B (walls B D E) R) : ∃! a, labelled B D E R t.size a := by
  have south : points ⟨false,R.x.lo,R.x.hi,R.y.lo,t.size.1⟩ ⊆ rim R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = R.y.lo at hy
    subst y
    exact ⟨⟨hx,le_rfl,t.size.2.le⟩,fun hp => lt_irrefl _ hp.2.1⟩
  have east : points ⟨true,R.y.lo,R.y.hi,R.x.hi,t.size.2⟩ ⊆ rim R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = R.x.hi at hx
    subst x
    exact ⟨⟨⟨t.size.1.le,le_rfl⟩,hy⟩,fun hp => lt_irrefl _ hp.1.2⟩
  have north : points ⟨false,R.x.lo,R.x.hi,R.y.hi,t.size.1⟩ ⊆ rim R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = R.y.hi at hy
    subst y
    exact ⟨⟨hx,t.size.2.le,le_rfl⟩,fun hp => lt_irrefl _ hp.2.2⟩
  have west : points ⟨true,R.y.lo,R.y.hi,R.x.lo,t.size.2⟩ ⊆ rim R := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = R.x.lo at hx
    subst x
    exact ⟨⟨⟨le_rfl,t.size.1.le⟩,hy⟩,fun hp => lt_irrefl _ hp.1.1⟩
  obtain ⟨a,ha,ua⟩ := label_of_side h hist _ (south.trans t.sides)
  obtain ⟨b,hb,ub⟩ := label_of_side h hist _ (east.trans t.sides)
  obtain ⟨c,hc,uc⟩ := label_of_side h hist _ (north.trans t.sides)
  obtain ⟨d,hd,ud⟩ := label_of_side h hist _ (west.trans t.sides)
  refine ⟨⟨a,b,c,d⟩,⟨ha,hb,hc,hd⟩,?_⟩
  rintro ⟨a',b',c',d'⟩ ⟨ha',hb',hc',hd'⟩
  rw [ua a' ha',ub b' hb',uc c' hc',ud d' hd']

end Lax610153Proofs
