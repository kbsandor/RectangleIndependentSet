import Lax610153Proofs.Through
import Lax610153Proofs.Shadow
import Lax610153Proofs.WallSides
import Lax610153Proofs.TileFinite
import Lax610153Proofs.Dense

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions Lax610153.Extensions

variable {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {e f : Tip} {w : Stroke}
open Lax610153.Tiling

/-- At height y take the maximal horizontal gap containing x.
Then expand its full open width vertically until the first wall on
either side. The finiteness of the segment union makes the second
contact set closed even though the width is open. -/
theorem tile_at_point {W : Region} (hc : IsClosed W) (hf : rim B ⊆ W)
    (hn : NoEnds B W) (hs : ∀ a b, IsClosed (shadow W a b))
    {x y : ℝ} (hi : (x,y) ∈ openBox B) (hp : (x,y) ∉ W) :
    ∃ R, Tile B W R ∧ (x,y) ∈ openBox R := by
  have hx : x ∈ Set.Ioo B.x.lo B.x.hi := hi.1
  have hy : y ∈ Set.Ioo B.y.lo B.y.hi := hi.2
  have lx : B.x.lo ≤ B.x.hi := (hx.1.trans hx.2).le
  have ly : B.y.lo ≤ B.y.hi := (hy.1.trans hy.2).le
  have X := hc.preimage (show Continuous (fun u : ℝ => (u,y)) from
    continuous_id.prodMk continuous_const)
  have L : (B.x.lo,y) ∈ W :=
    hf ⟨⟨⟨le_rfl,lx⟩,hy.1.le,hy.2.le⟩,fun h => lt_irrefl _ h.1.1⟩
  have R : (B.x.hi,y) ∈ W :=
    hf ⟨⟨⟨lx,le_rfl⟩,hy.1.le,hy.2.le⟩,fun h => lt_irrefl _ h.1.2⟩
  obtain ⟨a,b,al,ax,xb,br,ha,hb,gap⟩ := wall_gap X hx L R hp
  have bottom : B.y.lo ∈ shadow W a b :=
    ⟨x, ⟨ax,xb⟩, hf ⟨⟨⟨hx.1.le,hx.2.le⟩,le_rfl,ly⟩,fun h => lt_irrefl _ h.2.1⟩⟩
  have top : B.y.hi ∈ shadow W a b :=
    ⟨x, ⟨ax,xb⟩, hf ⟨⟨⟨hx.1.le,hx.2.le⟩,ly,le_rfl⟩,fun h => lt_irrefl _ h.2.2⟩⟩
  have avoid : y ∉ shadow W a b := by
    rintro ⟨u,hu,hit⟩
    exact gap u hu hit
  obtain ⟨c,d,cl,cy,yd,dr,hc',hd,space⟩ := wall_gap (hs a b) hy bottom top avoid
  let A : Box ℝ := ⟨⟨a,b⟩,⟨c,d⟩⟩
  have size : proper A := ⟨ax.trans xb,cy.trans yd⟩
  have sub : boxSet A ⊆ boxSet B := fun _ h =>
    ⟨⟨al.trans h.1.1,h.1.2.trans br⟩,cl.trans h.2.1,h.2.2.trans dr⟩
  have clear : Disjoint (openBox A) W := Set.disjoint_left.mpr fun {p} h hw =>
    space p.2 h.2 ⟨p.1,h.1,hw⟩
  refine ⟨A, ⟨size,sub,clear,touched_sides hc hf hn size sub clear ?_ ?_⟩, ⟨ax,xb⟩,cy,yd⟩
  · rintro _ (rfl | rfl)
    · exact ⟨y,⟨cy,yd⟩,ha⟩
    · exact ⟨y,⟨cy,yd⟩,hb⟩
  · rintro _ (rfl | rfl)
    · exact hc'
    · exact hd

theorem rectangular_tiling {W : Region} (size : proper B) (hn : NoEnds B W)
    {F : Set Segment} (finite : F.Finite) (hw : W = rim B ∪ ⋃ s ∈ F, points s) :
    Tiled B W := by
  subst W
  let W := rim B ∪ ⋃ s ∈ F, points s
  have hc : IsClosed W :=
    (rim_closed B).union (finite.isClosed_biUnion fun s _ => points_closed s)
  obtain ⟨X,Y,hx,hy,hg⟩ := wall_levels B finite
  have fin := tiles_finite B hx hy hg
  refine ⟨fin, tiles_disjoint B W, ?_⟩
  let U := ⋃ R ∈ {R | Tile B W R}, boxSet R
  have hu : IsClosed U := fin.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have sub : (Set.Ioo B.x.lo B.x.hi \ X) ×ˢ (Set.Ioo B.y.lo B.y.hi \ Y) ⊆ U := by
    rintro ⟨x,y⟩ ⟨⟨hx',xn⟩,⟨hy',yn⟩⟩
    have miss : (x,y) ∉ W := fun h => (hg _ h).elim xn yn
    obtain ⟨R,ht,hi⟩ := tile_at_point hc Set.subset_union_left hn
      (shadow_closed (B := B) finite) ⟨hx',hy'⟩ miss
    exact Set.mem_iUnion₂.mpr ⟨R,ht,⟨hi.1.1.le,hi.1.2.le⟩,hi.2.1.le,hi.2.2.le⟩
  intro p hp
  obtain ⟨R,ht,mem⟩ := Set.mem_iUnion₂.mp (closure_minimal sub hu (frame_dense size.1 size.2 hx hy hp))
  exact ⟨R,ht,mem⟩

theorem extended_tiling (size : proper B) (h : Diagram B D) (done : Complete B D E) :
    Tiled B (walls B D E) := by
  obtain ⟨F,fin,eq⟩ := wall_segments h done.1
  exact rectangular_tiling size (completed_no_ends done) fin eq

end Lax610153Proofs
