import Lax610153.TriangleGrid
import Lax610153.PlanarBags
import Lax610153Proofs.SharedGrid
import Lax610153Proofs.MosaicContact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.TriangleGrid Lax610153.PlanarBags
open scoped Classical

/-- The common grid labels each board cell by its unique tile. The
label classes are connected by sides and every geometric tile adjacency
is realized by a pair of neighboring cells. -/
theorem tile_labelling {B : Box ℝ} (V : Finset Region) (root : ↥V) (size : proper B)
    (cover : (⋃ T ∈ V, T) = boxSet B) (apart : (V : Set Region).PairwiseDisjoint interior)
    (reg : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) :
    ∃ (a b : ℤ) (tag : Site → ↥V), 0 < a ∧ 0 < b ∧
      (∀ x, ((board a b).filter (fun p => tag p = x)).Nonempty ∧
        linked ((board a b).filter (fun p => tag p = x))) ∧
      (∀ x y, (tileGraph V).Adj x y →
        ∃ u ∈ board a b, ∃ v ∈ board a b, tag u = x ∧ tag v = y ∧ neighbor u v) := by
  obtain ⟨f,g,a,b,U,hf,hg,pa,pb,frameEq,tileEq⟩ := shared_grid V size (fun T hT => (reg T hT).1)
  change boxSet B = mosaic f g (board a b) at frameEq
  have inBoard (x : ↥V) : U x.val ⊆ board a b := by
    apply (mosaic_subset_iff hf hg _ _).mp
    rw [← tileEq x.val x.2, ← frameEq, ← cover]
    exact fun _ h => Set.mem_iUnion₂.mpr ⟨x.val, x.2, h⟩
  have tileInterior (x : ↥V) (p : Site) (hp : p ∈ U x.val) :
      interior (boxSet (square f g p)) ⊆ interior x.val := by
    rw [tileEq x.val x.2]
    exact interior_mono (fun _ hit => Set.mem_iUnion₂.mpr ⟨p,hp,hit⟩)
  have owner (p : Site) (hp : p ∈ board a b) : ∃ x : ↥V, p ∈ U x.val := by
    obtain ⟨z,hz⟩ := box_open_nonempty (proper_square hf hg p)
    have inFrame : z ∈ boxSet B := frameEq.symm ▸ Set.mem_iUnion₂.mpr ⟨p,hp,interior_subset hz⟩
    rw [← cover] at inFrame
    obtain ⟨T,hT,hit⟩ := Set.mem_iUnion₂.mp inFrame
    rw [tileEq T hT] at hit
    obtain ⟨q,hq,inCell⟩ := Set.mem_iUnion₂.mp hit
    exact ⟨⟨T,hT⟩,(square_interior_unique hf hg hz inCell).symm ▸ hq⟩
  have unique (p : Site) (x y : ↥V) (hx : p ∈ U x.val) (hy : p ∈ U y.val) : x = y := by
    by_contra different
    obtain ⟨z,hz⟩ := box_open_nonempty (proper_square hf hg p)
    have ne : x.val ≠ y.val := fun eq => different (Subtype.ext eq)
    exact Set.disjoint_left.mp (apart x.2 y.2 ne) (tileInterior x p hx hz) (tileInterior y p hy hz)
  let tag (p : Site) : ↥V := if h : p ∈ board a b then (owner p h).choose else root
  have tagOwn (p : Site) (hp : p ∈ board a b) : p ∈ U (tag p).val := by
    simpa only [tag, dif_pos hp] using (owner p hp).choose_spec
  have classEq (x : ↥V) : (board a b).filter (fun p => tag p = x) = U x.val := by
    ext p
    constructor
    · intro hp
      obtain ⟨hboard,eq⟩ := Finset.mem_filter.mp hp
      exact eq ▸ tagOwn p hboard
    · intro hp
      have hboard := inBoard x hp
      exact Finset.mem_filter.mpr ⟨hboard,unique p (tag p) x (tagOwn p hboard) hp⟩
  refine ⟨a,b,tag,pa,pb,?_,?_⟩
  · intro x
    rw [classEq x]
    have conn : IsConnected (interior (mosaic f g (U x.val))) :=
      tileEq x.val x.2 ▸ (reg x.val x.2).2
    obtain ⟨z,hz⟩ := conn.nonempty
    obtain ⟨p,hp,_⟩ := Set.mem_iUnion₂.mp (interior_subset hz)
    exact ⟨⟨p,hp⟩,cell_linked hf hg _ conn.isPreconnected⟩
  · intro x y adjacent
    obtain ⟨different,e,contact⟩ := adjacent
    have disjoint := apart x.2 y.2 (fun eq => different (Subtype.ext eq))
    rw [tileEq x.val x.2, tileEq y.val y.2] at disjoint contact
    obtain ⟨p,hp,q,hq,side⟩ := mosaic_contact hf hg (U x.val) (U y.val) disjoint e contact
    have hp' := inBoard x hp
    have hq' := inBoard y hq
    exact ⟨p,hp',q,hq',unique p (tag p) x (tagOwn p hp') hp,
      unique q (tag q) y (tagOwn q hq') hq,side⟩

end Lax610153Proofs
