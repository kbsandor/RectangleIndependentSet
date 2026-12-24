import Lax610153Proofs.ArcRays
import Lax610153Proofs.CornerPatterns
import Lax610153Proofs.FirstShortcut
import Lax610153Proofs.RayOccupancy

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.BoundaryRays Lax610153.LinkChains

private theorem cut_ray_distance (p : Point) (v s : Bool) {t : ℝ} (ht : 0 ≤ t) :
    dist (ray p v s t) p = t := by
  obtain ⟨x, y⟩ := p
  cases v <;> cases s <;>
    simp only [ray, offset, Bool.false_eq_true, if_false, if_true,
      dist_prod_same_left, dist_prod_same_right, Real.dist_eq] <;>
    simp only [show x - t - x = -t by ring, show x + t - x = t by ring,
      show y - t - y = -t by ring, show y + t - y = t by ring, abs_neg, abs_of_nonneg ht]

private theorem center_mem_of_germ {O : Region} {p : Point} {v s : Bool}
    (closed : IsClosed O) (h : germ O p v s) : p ∈ O := by
  rw [← closed.closure_eq]
  refine Metric.mem_closure_iff.mpr fun d hd => ?_
  obtain ⟨ε, he, near⟩ := h
  obtain ⟨t, ht, room⟩ := exists_between (lt_min he hd)
  refine ⟨ray p v s t, near t ⟨ht, room.trans_le (min_le_left _ _)⟩, ?_⟩
  rw [dist_comm, cut_ray_distance p v s ht.le]
  exact room.trans_le (min_le_right _ _)

private theorem cut_germ_sub {U V : Region} {p : Point} {v s : Bool}
    (sub : U ⊆ V) (h : germ U p v s) : germ V p v s := by
  obtain ⟨d, hd, near⟩ := h
  exact ⟨d, hd, fun t ht => sub (near t ht)⟩

/-- A child corner away from the chain's vertices retains its tag in the parent
and lies on the old boundary. -/
theorem cut_corners {P C O : Region} {l : ℕ} {x : ℕ → Point}
    (parent : IsRegion P) (child : IsRegion C) (sub : C ⊆ P)
    (closed : IsClosed O) (old : O ⊆ frontier P)
    (axis : axisChain Set.univ l x) (simple : simpleChain l x)
    (inside : trace l x ⊆ P) (front : frontier C ⊆ O ∪ trace l x) :
    ∀ z ∈ corners C, z.1 ∈ vertices l x ∨ (z ∈ corners P ∧ z.1 ∈ O) := by
  intro z corner
  by_cases vertex : z.1 ∈ vertices l x
  · exact Or.inl vertex
  right
  have inherit (v s : Bool) (change : changes C z.1 v s)
      (avoid : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ray z.1 v s t ∉ trace l x) :
      changes P z.1 v s ∧ z.1 ∈ O := by
    obtain ⟨d, hd, rim⟩ := (ray_occupancy child z.1 v s).2.mpr change
    obtain ⟨δ, hδ, miss⟩ := avoid
    have locallyOld : germ O z.1 v s := by
      refine ⟨min d δ, lt_min hd hδ, fun t ht => ?_⟩
      exact (front (rim t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)).resolve_right
        (miss t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩)
    exact ⟨(ray_occupancy parent z.1 v s).2.mp (cut_germ_sub old locallyOld),
      center_mem_of_germ closed locallyOld⟩
  by_cases hit : z.1 ∈ trace l x
  · obtain ⟨v, line, across⟩ := arc_rays axis simple hit vertex
    have sideOccupied (s : Bool) : side P z.1 v s true ∨ side P z.1 v s false :=
      (ray_occupancy parent z.1 v s).1.mp (cut_germ_sub inside (line s))
    have other (s : Bool) (change : changes C z.1 (!v) s) :
        changes P z.1 (!v) s ∧ z.1 ∈ O :=
      inherit (!v) s change (across s)
    obtain ⟨s, change⟩ := corner_changes corner (!v)
    exact ⟨corner_straight corner sub v sideOccupied (fun s h => (other s h).1),
      (other s change).2⟩
  · obtain ⟨δ, hδ, near⟩ := Metric.isOpen_iff.mp
      (trace_compact l x).isClosed.isOpen_compl z.1 hit
    have all (v s : Bool) (change : changes C z.1 v s) :
        changes P z.1 v s ∧ z.1 ∈ O := by
      refine inherit v s change ⟨δ, hδ, fun t ht => near ?_⟩
      rw [Metric.mem_ball, cut_ray_distance z.1 v s ht.1.le]
      exact ht.2
    obtain ⟨s, change⟩ := corner_changes corner true
    exact ⟨corner_inherit corner sub (fun v s change => (all v s change).1), (all true s change).2⟩

end Lax610153Proofs
