import Lax610153.LinkChains
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid

/-- The link between the outer points is covered by the two original
links, including when the walk reverses direction at the common point. -/
theorem aligned_join {a b c : Point}
    (same : (a.1 = b.1 ∧ b.1 = c.1) ∨ (a.2 = b.2 ∧ b.2 = c.2)) :
    Set.uIcc a c ⊆ Set.uIcc a b ∪ Set.uIcc b c := by
  intro p hp
  rw [Set.uIcc_prod_eq] at hp
  rcases same with ⟨ab,bc⟩ | ⟨ab,bc⟩
  · have ac := ab.trans bc
    have x : p.1 = a.1 := by simpa [← ac] using hp.1
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b.2) hp.2 with before | after
    · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [← ab,x],before⟩)
    · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [← bc,← ab,x],after⟩)
  · have ac := ab.trans bc
    have y : p.2 = a.2 := by simpa [← ac] using hp.2
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b.1) hp.1 with before | after
    · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨before,by simp [← ab,y]⟩)
    · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨after,by simp [← bc,← ab,y]⟩)

private theorem node_aligned {f g : ℤ → ℝ} {x y z : Site}
    (same : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) :
    ((node f g x).1 = (node f g y).1 ∧ (node f g y).1 = (node f g z).1) ∨
      ((node f g x).2 = (node f g y).2 ∧ (node f g y).2 = (node f g z).2) :=
  same.imp (fun h => ⟨congrArg f h.1,congrArg f h.2⟩) (fun h => ⟨congrArg g h.1,congrArg g h.2⟩)

theorem join_axis {f g : ℤ → ℝ} {x y z : Site} (_hf : StrictMono f) (_hg : StrictMono g)
    (same : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) :
    Set.uIcc (node f g x) (node f g z) ⊆
      Set.uIcc (node f g x) (node f g y) ∪ Set.uIcc (node f g y) (node f g z) :=
  aligned_join (node_aligned same)

/-- Compress two links that avoid a forbidden set between their
endpoints. The common joint must also be clear. -/
theorem open_join_aligned {a b c : Point} {A : Region}
    (same : (a.1 = b.1 ∧ b.1 = c.1) ∨ (a.2 = b.2 ∧ b.2 = c.2))
    (left : Disjoint (Set.uIcc a b \ {a,b}) A) (right : Disjoint (Set.uIcc b c \ {b,c}) A)
    (joint : b ∉ A) : Disjoint (Set.uIcc a c \ {a,c}) A := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hp,excluded⟩ forbidden
  have notB : p ≠ b := fun h => joint (h ▸ forbidden)
  have neither : p ≠ a ∧ p ≠ c := by simpa using excluded
  rcases aligned_join same hp with first | second
  · exact Set.disjoint_left.mp left ⟨first,by simp [neither.1,notB]⟩ forbidden
  · exact Set.disjoint_left.mp right ⟨second,by simp [notB,neither.2]⟩ forbidden

theorem open_join_axis {f g : ℤ → ℝ} {x y z : Site} {A : Region}
    (_hf : StrictMono f) (_hg : StrictMono g)
    (same : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2)
    (left : Disjoint (Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y}) A)
    (right : Disjoint (Set.uIcc (node f g y) (node f g z) \ {node f g y,node f g z}) A)
    (joint : node f g y ∉ A) :
    Disjoint (Set.uIcc (node f g x) (node f g z) \ {node f g x,node f g z}) A :=
  open_join_aligned (node_aligned same) left right joint

private theorem horizontal_hit_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (onEdge : p ∈ Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
    (hit : p ∈ mosaic f g W) :
    node f g x ∈ mosaic f g W ∧ node f g (east x) ∈ mosaic f g W := by
  obtain ⟨a,b⟩ := p
  obtain ⟨on,ends⟩ := onEdge
  rw [horizontal_edge_eq hf] at on
  obtain ⟨bounds,hb⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp hb
  have lower : f x.1 < a := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
  have upper : a < f (x.1+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
  have occ := (horizontal_edge_status hf hg W x ⟨lower,upper⟩).1.mp hit
  have wholeOpen : Set.Ioo (f x.1) (f (x.1+1)) ×ˢ {g x.2} ⊆ mosaic f g W := by
    rintro ⟨u,v⟩ ⟨inner,eq⟩
    obtain rfl := Set.mem_singleton_iff.mp eq
    exact (horizontal_edge_status hf hg W x inner).1.mpr occ
  have whole := closure_minimal wholeOpen (region_isClosed (mosaic_region hf hg W))
  rw [closure_prod_eq, closure_Ioo (lower.trans upper).ne, isClosed_singleton.closure_eq,
    ← horizontal_edge_eq hf] at whole
  exact ⟨whole Set.left_mem_uIcc,whole Set.right_mem_uIcc⟩

private theorem vertical_hit_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (onEdge : p ∈ Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
    (hit : p ∈ mosaic f g W) :
    node f g x ∈ mosaic f g W ∧ node f g (north x) ∈ mosaic f g W := by
  obtain ⟨a,b⟩ := p
  obtain ⟨on,ends⟩ := onEdge
  rw [vertical_edge_eq hg] at on
  obtain ⟨ha,bounds⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp ha
  have lower : g x.2 < b := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
  have upper : b < g (x.2+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
  have occ := (vertical_edge_status hf hg W x ⟨lower,upper⟩).1.mp hit
  have wholeOpen : {f x.1} ×ˢ Set.Ioo (g x.2) (g (x.2+1)) ⊆ mosaic f g W := by
    rintro ⟨u,v⟩ ⟨eq,inner⟩
    obtain rfl := Set.mem_singleton_iff.mp eq
    exact (vertical_edge_status hf hg W x inner).1.mpr occ
  have whole := closure_minimal wholeOpen (region_isClosed (mosaic_region hf hg W))
  rw [closure_prod_eq, isClosed_singleton.closure_eq, closure_Ioo (lower.trans upper).ne,
    ← vertical_edge_eq hg] at whole
  exact ⟨whole Set.left_mem_uIcc,whole Set.right_mem_uIcc⟩

/-- If the relative interior of a cardinal grid edge meets a mosaic,
both ends are in the mosaic. -/
theorem open_edge_hit_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {p : Point}
    (onEdge : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
    (hit : p ∈ mosaic f g W) :
    node f g x ∈ mosaic f g W ∧ node f g y ∈ mosaic f g W := by
  have opposite : p ∈ Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x} := by
    rwa [Set.uIcc_comm,Set.pair_comm]
  rcases adj with eastward | northward | westward | southward
  · subst y
    exact horizontal_hit_ends hf hg W x onEdge hit
  · subst y
    exact vertical_hit_ends hf hg W x onEdge hit
  · subst x
    exact (horizontal_hit_ends hf hg W y opposite hit).symm
  · subst x
    exact (vertical_hit_ends hf hg W y opposite hit).symm

/-- A cardinal edge whose starting site misses the mosaic cannot meet
it before reaching the other site. -/
theorem contact_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y)
    (outside : node f g x ∉ mosaic f g W) :
    Disjoint (Set.uIcc (node f g x) (node f g y) \ {node f g y}) (mosaic f g W) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨on,notEnd⟩ hit
  have notStart : p ≠ node f g x := fun same => outside (same ▸ hit)
  have strict : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y} :=
    ⟨on,by simpa [notStart] using notEnd⟩
  exact outside (open_edge_hit_ends hf hg W adj strict hit).1

end Lax610153Proofs
