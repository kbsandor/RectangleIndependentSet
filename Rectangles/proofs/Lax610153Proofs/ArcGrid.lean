import Lax610153Proofs.ArcNet
import Lax610153Proofs.RegionGrid

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.LinkChains Lax610153.Detours Lax610153.PlaneNet

private theorem region_grid_vertices {P : Region} (reg : IsRegion P) (Z : Finset Point) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site), StrictMono f ∧ StrictMono g ∧
      mosaic f g W = P ∧ ∀ z ∈ Z, ∃ q, node f g q = z := by
  classical
  obtain ⟨n, R, sizes, description⟩ := reg
  let ends (I : Fin n → Interval ℝ) :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have endpoints (I : Fin n → Interval ℝ) (i : Fin n) :
      (I i).lo ∈ ends I ∧ (I i).hi ∈ ends I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, mapX⟩ := grid_axes (Z.image Prod.fst ∪ ends fun i => (R i).x)
  obtain ⟨g, hg, mapY⟩ := grid_axes (Z.image Prod.snd ∪ ends fun i => (R i).y)
  choose l hl using fun i => mapX _ (Finset.mem_union_right _ (endpoints (fun j => (R j).x) i).1)
  choose r hr using fun i => mapX _ (Finset.mem_union_right _ (endpoints (fun j => (R j).x) i).2)
  choose u hu using fun i => mapY _ (Finset.mem_union_right _ (endpoints (fun j => (R j).y) i).1)
  choose v hv using fun i => mapY _ (Finset.mem_union_right _ (endpoints (fun j => (R j).y) i).2)
  let cells (i : Fin n) := (Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))
  have each (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have lr : l i < r i := hf.lt_iff_lt.mp (by rw [hl i, hr i]; exact (sizes i).1)
    have uv : u i < v i := hg.lt_iff_lt.mp (by rw [hu i, hv i]; exact (sizes i).2)
    change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg lr uv, hl i, hr i, hu i, hv i]
  let W := Finset.univ.biUnion cells
  refine ⟨f, g, W, hf, hg, ?_, ?_⟩
  · rw [description]
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      have inCell : x ∈ mosaic f g (cells i) := Set.mem_iUnion₂.mpr ⟨p, hpi, atP⟩
      exact Set.mem_iUnion.mpr ⟨i, each i ▸ inCell⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have inCell : x ∈ mosaic f g (cells i) := (each i).symm ▸ hi
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp inCell
      exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩, atP⟩
  · intro z hz
    obtain ⟨a, ha⟩ := mapX z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    obtain ⟨b, hb⟩ := mapY z.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    exact ⟨(a,b), Prod.ext ha hb⟩

/-- Put a disk and the bends of an orthogonal arc on the same grid.
The arc drawing has odd incidence exactly at its endpoints. -/
theorem arc_grid {P K : Region} {a b : Point} {m : ℕ}
    (disk : IsDisk P) (ne : a ≠ b) (arcK : arc a b m K) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site) (p q : Site) (H : Net),
      StrictMono f ∧ StrictMono g ∧ W.Nonempty ∧ mosaic f g W = P ∧
      node f g p = a ∧ node f g q = b ∧ Drawing H ∧ lines f g H = K ∧
      (∀ v, evenAt H v ↔ v ≠ p ∧ v ≠ q) := by
  classical
  obtain ⟨l, _, x, axis, simple, start, finish, traceK⟩ := arcK
  obtain ⟨f, g, W, hf, hg, Warea, grid⟩ :=
    region_grid_vertices disk.1 ((Finset.range (l+1)).image x)
  have sites (i : ℕ) (hi : i ≤ l) : ∃ p, node f g p = x i :=
    grid (x i) (Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  obtain ⟨p, hp⟩ := sites 0 (Nat.zero_le _)
  obtain ⟨q, hq⟩ := sites l le_rfl
  have diff : x 0 ≠ x l := fun eq => ne (start.symm.trans (eq.trans finish))
  obtain ⟨H, draw, Harea, parity⟩ := arc_net hf hg axis simple diff sites
  have positive : 0 < l := Nat.pos_of_ne_zero fun zero => diff (congrArg x zero.symm)
  have aTrace : a ∈ trace l x := ⟨0,positive,start ▸ Set.left_mem_uIcc⟩
  have cover : lines f g H = K := by rw [Harea, ← traceK, Set.insert_eq_of_mem aTrace]
  have nonempty : W.Nonempty := by
    by_contra! empty
    have Pempty : P = ∅ := Warea.symm.trans (by simp [mosaic, empty])
    obtain ⟨γ, _, _, _, boundary⟩ := disk.2
    have onBoundary : γ 0 ∈ frontier P := boundary ▸ Set.mem_image_of_mem γ ⟨le_rfl, zero_le_one⟩
    simp [Pempty] at onBoundary
  have injective : Function.Injective (node f g) := fun _ _ eq =>
    Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq))
  refine ⟨f,g,W,p,q,H,hf,hg,nonempty,Warea,hp.trans start,hq.trans finish,draw,cover,?_⟩
  intro v
  simpa only [← hp, ← hq, injective.ne_iff] using parity v

end Lax610153Proofs
