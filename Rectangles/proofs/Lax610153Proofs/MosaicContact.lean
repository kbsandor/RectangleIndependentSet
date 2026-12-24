import Lax610153Proofs.CellLinked
import Lax610153Proofs.RimGraph

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.Spines Lax610153.Extensions Lax610153.Lines
open scoped Classical

/-- The interior of a cell determines its index, even where the mosaic
contains closed cells with shared sides. -/
theorem mosaic_subset_iff {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (U V : Finset Site) : mosaic f g U ⊆ mosaic f g V ↔ U ⊆ V := by
  constructor
  · intro sub i hi
    obtain ⟨x,hx⟩ := box_open_nonempty (proper_square hf hg i)
    have hit : x ∈ mosaic f g V := sub (Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hx⟩)
    obtain ⟨j,hj,hx'⟩ := Set.mem_iUnion₂.mp hit
    exact (square_interior_unique hf hg hx hx').symm ▸ hj
  · intro sub x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,sub hi,hx⟩

private theorem interval_index_gap {f : ℤ → ℝ} (hf : StrictMono f)
    {i j : ℤ} {x : ℝ} (a : x ∈ Set.Icc (f i) (f (i+1))) (b : x ∈ Set.Icc (f j) (f (j+1))) :
    i ≤ j+1 ∧ j ≤ i+1 :=
  ⟨hf.le_iff_le.mp (a.1.trans b.2),hf.le_iff_le.mp (b.1.trans a.2)⟩

private theorem interval_common_point {f : ℤ → ℝ} (hf : StrictMono f)
    {i j : ℤ} {x y : ℝ} (diff : i ≠ j)
    (xi : x ∈ Set.Icc (f i) (f (i+1))) (xj : x ∈ Set.Icc (f j) (f (j+1)))
    (yi : y ∈ Set.Icc (f i) (f (i+1))) (yj : y ∈ Set.Icc (f j) (f (j+1))) : x = y := by
  rcases lt_or_gt_of_ne diff with lt | gt
  · have level : f (i+1) ≤ f j := hf.monotone (by omega)
    exact le_antisymm (xi.2.trans (level.trans yj.1)) (yi.2.trans (level.trans xj.1))
  · have level : f (j+1) ≤ f i := hf.monotone (by omega)
    exact le_antisymm (xj.2.trans (level.trans yi.1)) (yj.2.trans (level.trans xi.1))

private theorem shared_square_side {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {i j : Site} (diff : i ≠ j) {p q : Point} (distinct : p ≠ q)
    (pi : p ∈ boxSet (square f g i)) (pj : p ∈ boxSet (square f g j))
    (qi : q ∈ boxSet (square f g i)) (qj : q ∈ boxSet (square f g j)) :
    neighbor i j := by
  have axis : i.1 = j.1 ∨ i.2 = j.2 := by
    by_contra! no
    exact distinct (Prod.ext (interval_common_point hf no.1 pi.1 pj.1 qi.1 qj.1)
      (interval_common_point hg no.2 pi.2 pj.2 qi.2 qj.2))
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  have gapX := interval_index_gap hf pi.1 pj.1
  have gapY := interval_index_gap hg pi.2 pj.2
  have ne : ¬ (a = c ∧ b = d) := fun h => diff (Prod.ext h.1 h.2)
  change a = c ∨ b = d at axis
  simp only [neighbor,east,north,Prod.ext_iff]
  omega

/-- A positive-length contact between two disjoint-interior mosaics
certifies a side adjacency between their occupied cells. -/
theorem mosaic_contact {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (U V : Finset Site) (apart : Disjoint (interior (mosaic f g U)) (interior (mosaic f g V)))
    (e : Segment) (sub : points e ⊆ mosaic f g U ∩ mosaic f g V) :
    ∃ i ∈ U, ∃ j ∈ V, neighbor i j := by
  let S := fun i => boxSet (square f g i)
  have chooseCell (W : Finset Site) {s : Segment} (cover : points s ⊆ mosaic f g W) :
      ∃ i ∈ W, ∃ t : Segment, points t ⊆ points s ∩ S i := by
    have closed (T : Region) (hT : T ∈ W.image S) : IsClosed T := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
      exact isClosed_Icc.prod isClosed_Icc
    have cover' : points s ⊆ ⋃ T ∈ W.image S, T := by
      intro z hz
      obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp (cover hz)
      exact Set.mem_iUnion₂.mpr ⟨S i,Finset.mem_image_of_mem S hi,hit⟩
    obtain ⟨T,hT,t,hit⟩ := cover_subsegment (W.image S) closed cover'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨i,hi,t,hit⟩
  obtain ⟨i,hi,s,hs⟩ := chooseCell U (fun _ hz => (sub hz).1)
  obtain ⟨j,hj,t,ht⟩ := chooseCell V (fun _ hz => (sub (hs hz).1).2)
  have diff : i ≠ j := by
    rintro rfl
    obtain ⟨x,hx⟩ := box_open_nonempty (proper_square hf hg i)
    have inU : S i ⊆ mosaic f g U := fun _ h => Set.mem_iUnion₂.mpr ⟨i,hi,h⟩
    have inV : S i ⊆ mosaic f g V := fun _ h => Set.mem_iUnion₂.mpr ⟨i,hj,h⟩
    exact Set.disjoint_left.mp apart (interior_mono inU hx) (interior_mono inV hx)
  have lo : along t t.lo ∈ points t := along_mem.mpr ⟨le_rfl,t.length_pos.le⟩
  have hi' : along t t.hi ∈ points t := along_mem.mpr ⟨t.length_pos.le,le_rfl⟩
  have distinct : along t t.lo ≠ along t t.hi :=
    fun eq => t.length_pos.ne (along_injective t eq)
  exact ⟨i,hi,j,hj,shared_square_side hf hg diff distinct
    (hs (ht lo).1).2 (ht lo).2 (hs (ht hi').1).2 (ht hi').2⟩

end Lax610153Proofs
