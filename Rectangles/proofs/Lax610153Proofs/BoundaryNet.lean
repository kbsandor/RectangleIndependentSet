import Lax610153.PlaneNet
import Lax610153Proofs.BoundaryDegree

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime Lax610153.PlaneNet
open scoped Classical

private theorem boundary_from_link {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {z : Point}
    (on : z ∈ Set.uIcc (node f g x) (node f g y))
    (rim : z ∈ frontier (mosaic f g W)) : z ∈ lines f g (edge W) := by
  have byNode (p : Site) (hp : node f g p ∈ frontier (mosaic f g W)) :
      node f g p ∈ lines f g (edge W) := by
    obtain ⟨q,e⟩ := (node_on_frontier hf hg W p).mp hp
    exact ⟨p,q,e,Set.left_mem_uIcc⟩
  by_cases endpoint : z ∈ ({node f g x,node f g y} : Set Point)
  · rcases Set.mem_insert_iff.mp endpoint with eq | eq
    · subst z
      exact byNode x rim
    · obtain rfl := Set.mem_singleton_iff.mp eq
      exact byNode y rim
  exact ⟨x,y,open_frontier_edge hf hg W adj ⟨on,endpoint⟩ rim,on⟩

/-- The grid boundary edges, including their endpoints, cover the
entire geometric frontier of the mosaic. -/
theorem boundary_lines {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) : lines f g (edge W) = frontier (mosaic f g W) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,q,e,hz⟩
    exact edge_frontier hf hg e hz
  intro z rim
  have closed := region_isClosed (mosaic_region hf hg W)
  have hit : z ∈ mosaic f g W := closed.closure_eq ▸ rim.1
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have sub : boxSet (square f g p) ⊆ mosaic f g W :=
    fun _ h => Set.mem_iUnion₂.mpr ⟨p,hp,h⟩
  have cellRim : z ∈ frontier (boxSet (square f g p)) :=
    ⟨subset_closure inCell,fun inside => rim.2 (interior_mono sub inside)⟩
  have hx : f p.1 ≤ f (p.1+1) := hf.monotone (by omega)
  have hy : g p.2 ≤ g (p.2+1) := hg.monotone (by omega)
  change z ∈ frontier (Set.Icc (f p.1) (f (p.1+1)) ×ˢ Set.Icc (g p.2) (g (p.2+1))) at cellRim
  rw [frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,
    frontier_Icc hx,frontier_Icc hy] at cellRim
  rcases cellRim with ⟨zx,zy⟩ | ⟨zx,zy⟩
  · rcases Set.mem_insert_iff.mp zy with lower | upper
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor p (east p)) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,Set.mem_singleton_iff.mpr lower⟩
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor (north p) (east (north p))) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,upper⟩
  · rcases Set.mem_insert_iff.mp zx with lower | upper
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor p (north p)) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨Set.mem_singleton_iff.mpr lower,zy⟩
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor (east p) (north (east p))) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨upper,zy⟩

private def nextTime (U : ℝ → Prop) (a b : ℝ) :=
  (a < b ∧ ∀ v, U v → ¬ (a < v ∧ v < b)) ∨
    (b < a ∧ ∀ v, U v → ¬ (v < b ∨ a < v))

private theorem next_unique {U : ℝ → Prop} {a b c : ℝ} (hb : U b) (hc : U c)
    (ab : nextTime U a b) (ac : nextTime U a c) : b = c := by
  rcases ab with ⟨ab,skipB⟩ | ⟨ba,skipB⟩ <;> rcases ac with ⟨ac,skipC⟩ | ⟨ca,skipC⟩
  · rcases lt_trichotomy b c with lt | rfl | gt
    · exact (skipC b hb ⟨ab,lt⟩).elim
    · rfl
    · exact (skipB c hc ⟨ac,gt⟩).elim
  · exact (skipC b hb (Or.inr ab)).elim
  · exact (skipB c hc (Or.inr ac)).elim
  · rcases lt_trichotomy b c with lt | rfl | gt
    · exact (skipC b hb (Or.inl lt)).elim
    · rfl
    · exact (skipB c hc (Or.inl gt)).elim

private theorem reflect_next {U : ℝ → Prop} {a b : ℝ} (h : nextTime U a b) :
    nextTime (fun t => U (-t)) (-b) (-a) := by
  rcases h with ⟨lt,skip⟩ | ⟨lt,skip⟩
  · refine Or.inl ⟨neg_lt_neg lt,fun v hv h => skip (-v) hv ⟨?_,?_⟩⟩
    · linarith [h.2]
    · linarith [h.1]
  · refine Or.inr ⟨neg_lt_neg lt,fun v hv h => skip (-v) hv ?_⟩
    rcases h with less | more
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private theorem prev_unique {U : ℝ → Prop} {a b c : ℝ} (hb : U b) (hc : U c)
    (ba : nextTime U b a) (ca : nextTime U c a) : b = c := by
  have eq := next_unique (U := fun v => U (-v)) (a := -a) (b := -b) (c := -c)
    (by simpa using hb) (by simpa using hc) (reflect_next ba) (reflect_next ca)
  exact neg_injective eq

private theorem boundary_edge_ne {W : Finset Site} {x y : Site} (h : edge W x y) : x ≠ y := by
  rintro rfl
  simp [edge,east,north,Prod.ext_iff] at h

/-- At a vertex of a disk boundary, the two grid neighbors are its
next and previous vertices in the circular traversal. -/
theorem disk_two {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (disk : IsDisk (mosaic f g W)) :
    ∀ p ∈ support (edge W), twoAt (edge W) p := by
  obtain ⟨_,γ,cont,ends,inj,image⟩ := disk
  have traversal (x : Site) (hx : x ∈ support (edge W)) :
      ∃ t ∈ Set.Ico (0 : ℝ) 1, γ t = node f g x := by
    have hit := (node_on_frontier hf hg W x).mpr hx
    rw [← image] at hit
    obtain ⟨t,ht,eq⟩ := hit
    rcases ht.2.lt_or_eq with before | rfl
    · exact ⟨t,⟨ht.1,before⟩,eq⟩
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,ends.trans eq⟩
  choose! τ tRange tValue using traversal
  have locate (x : Site) (hx : ∃ y, edge W x y) :
      τ x ∈ Set.Ico 0 1 ∧ γ (τ x) = node f g x := ⟨tRange x hx,tValue x hx⟩
  have clockInj {x y : Site} (hx : x ∈ support (edge W)) (hy : y ∈ support (edge W))
      (eq : τ x = τ y) : x = y := by
    have same := (tValue x hx).symm.trans ((congrArg γ eq).trans (tValue y hy))
    exact Prod.ext (hf.injective (congrArg Prod.fst same)) (hg.injective (congrArg Prod.snd same))
  intro p hp
  let U := times W τ
  have atTime {x : Site} (hx : edge W p x) : U (τ x) := ⟨x,⟨p,edge_swap W p x hx⟩,rfl⟩
  have otherSite {x y : Site} (hx : edge W p x) (hy : edge W p y) (eq : τ x = τ y) : x = y :=
    clockInj ⟨p,edge_swap W p x hx⟩ ⟨p,edge_swap W p y hy⟩ eq
  have around {x : Site} (hx : edge W p x) : nextTime U (τ p) (τ x) ∨ nextTime U (τ x) (τ p) := by
    have ne : τ p ≠ τ x := fun eq => boundary_edge_ne hx (clockInj hp ⟨p,edge_swap W p x hx⟩ eq)
    rcases lt_or_gt_of_ne ne with forward | backward
    · rcases edge_time_gap hf hg W cont ends inj image τ locate hx forward with before | after
      · exact Or.inl (Or.inl ⟨forward,before⟩)
      · exact Or.inr (Or.inr ⟨forward,after⟩)
    · rcases edge_time_gap hf hg W cont ends inj image τ locate (edge_swap W p x hx) backward
        with before | after
      · exact Or.inr (Or.inl ⟨backward,before⟩)
      · exact Or.inl (Or.inr ⟨backward,after⟩)
  obtain ⟨u,v,ne,eu,ev⟩ := grid_two W p hp
  have ordered : ∃ a b, a ≠ b ∧ edge W p a ∧ edge W p b ∧
      nextTime U (τ p) (τ a) ∧ nextTime U (τ b) (τ p) := by
    rcases around eu with un | up <;> rcases around ev with vn | vp
    · exact (ne (otherSite eu ev (next_unique (atTime eu) (atTime ev) un vn))).elim
    · exact ⟨u,v,ne,eu,ev,un,vp⟩
    · exact ⟨v,u,ne.symm,ev,eu,vn,up⟩
    · exact (ne (otherSite eu ev (prev_unique (atTime eu) (atTime ev) up vp))).elim
  obtain ⟨a,b,different,ea,eb,an,bp⟩ := ordered
  refine ⟨a,b,different,fun z => ⟨?_,?_⟩⟩
  · intro ez
    rcases around ez with zn | zp
    · exact Or.inl (otherSite ez ea (next_unique (atTime ez) (atTime ea) zn an))
    · exact Or.inr (otherSite ez eb (prev_unique (atTime ez) (atTime eb) zp bp))
  · rintro (rfl | rfl)
    · exact ea
    · exact eb

end Lax610153Proofs
