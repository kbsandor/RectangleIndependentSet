import Lax610153.CellGrid
import Lax610153Proofs.ReflexOrigin
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

variable {P Q : Region} {p x : Point} {r u : Bool}

theorem quadrant_sub (sub : P ⊆ Q) (inside : quadrant P p r u) : quadrant Q p r u := by
  obtain ⟨δ,pos,fill⟩ := inside
  exact ⟨δ,pos,fun a ha b hb => sub (fill a ha b hb)⟩

/-- Pass to the closed quadrant by continuity, including both axes. -/
theorem closed_sector (closed : IsClosed P) (inside : quadrant P p r u) :
    ∃ δ > 0, ∀ a ∈ Set.Icc 0 δ, ∀ b ∈ Set.Icc 0 δ, (offset p.1 a r,offset p.2 b u) ∈ P := by
  obtain ⟨δ,pos,fill⟩ := inside
  let j (z : Point) : Point := (offset p.1 z.1 r,offset p.2 z.2 u)
  have maps : Set.MapsTo j (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) P :=
    fun z hz => fill _ hz.1 _ hz.2
  have cont : Continuous j := by
    cases r <;> cases u <;> simp only [j,offset,if_true,if_false,Bool.false_eq_true] <;> fun_prop
  have c := maps.closure cont
  rw [closure_prod_eq,closure_Ioo pos.ne,closed.closure_eq] at c
  exact ⟨δ,pos,fun a ha b hb => c (x := (a,b)) ⟨ha,hb⟩⟩

theorem quadrant_vertex (closed : IsClosed P) (inside : quadrant P p r u) : p ∈ P := by
  obtain ⟨δ,pos,c⟩ := closed_sector closed inside
  simpa [offset] using c 0 ⟨le_rfl,pos.le⟩ 0 ⟨le_rfl,pos.le⟩

private theorem offset_window {p a d : ℝ} (ha : a ∈ Set.Ioo (p-d) (p+d)) :
    ∃ r : Bool, ∃ t ∈ Set.Icc 0 d, offset p t r = a := by
  rcases le_total p a with h|h
  · exact ⟨true,a-p,⟨sub_nonneg.mpr h,by linarith [ha.2]⟩,by simp [offset]⟩
  · exact ⟨false,p-a,⟨sub_nonneg.mpr h,by linarith [ha.1]⟩,by simp [offset]⟩

theorem interior_quadrants (closed : IsClosed P) :
    p ∈ interior P ↔ ∀ r u, quadrant P p r u := by
  constructor
  · intro hp r u
    obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo] at sub
    refine ⟨δ,pos,?_⟩
    intro a ha b hb
    apply sub
    constructor
    · cases r <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [ha.1,ha.2]
    · cases u <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [hb.1,hb.2]
  intro all
  choose d pos fill using fun r u => closed_sector closed (all r u)
  obtain ⟨i,_,low⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × Bool))
    (fun i => d i.1 i.2) Finset.univ_nonempty
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨_,pos i.1 i.2,?_⟩
  rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  obtain ⟨r,t,ht,rfl⟩ := offset_window ha
  obtain ⟨u,z,hz,rfl⟩ := offset_window hb
  have le : d i.1 i.2 ≤ d r u := low (r,u) (Finset.mem_univ _)
  exact fill r u _ ⟨ht.1,ht.2.trans le⟩ _ ⟨hz.1,hz.2.trans le⟩

theorem component_sub (closed : IsClosed P) (x : Point) : component P x ⊆ P :=
  closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) closed

/-- A point on the closure of an open component can belong to the
ambient open set only in that same component. -/
theorem component_mem (inP : p ∈ interior P) (inC : p ∈ component P x) :
    p ∈ connectedComponentIn (interior P) x := by
  by_cases hx : x ∈ interior P
  · let U := connectedComponentIn (interior P) x
    have pc : IsPreconnected U := isPreconnected_connectedComponentIn
    have ext : IsPreconnected (insert p U) := pc.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset_iff.mpr ⟨inC,subset_closure⟩)
    exact ext.subset_connectedComponentIn (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (Set.insert_subset_iff.mpr ⟨inP,connectedComponentIn_subset _ _⟩) (Set.mem_insert _ _)
  · simp [component,connectedComponentIn_eq_empty hx] at inC

theorem component_open_part (closed : IsClosed P) (x : Point) :
    interior (component P x) = connectedComponentIn (interior P) x := by
  refine Set.Subset.antisymm (fun _ hp => component_mem
    (interior_mono (component_sub closed x) hp) (interior_subset hp)) ?_
  exact interior_maximal subset_closure isOpen_interior.connectedComponentIn

/-- TeX lines 907–913. Three occupied quadrants in the component give
three in the ambient closed set. A fourth would put the vertex inside
both the ambient set and the open component. -/
theorem component_reflex (closed : IsClosed P) (h : reflexAt (component P x) p) :
    reflexAt P p := by
  obtain ⟨r,u,absent,present⟩ := h
  have three := fun a b neq => quadrant_sub (component_sub closed x) (present a b neq)
  refine ⟨r,u,?_,three⟩
  intro last
  have inside : p ∈ interior P := by
    apply (interior_quadrants closed).mpr
    intro a b
    by_cases eq : (a,b) = (r,u)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact last
    exact three a b eq
  have mem : p ∈ component P x := quadrant_vertex isClosed_closure
    (present (!r) u (by cases r <;> simp))
  have interiorC : p ∈ interior (component P x) := by
    rw [component_open_part closed]
    exact component_mem inside mem
  exact absent ((interior_quadrants isClosed_closure).mp interiorC r u)

theorem component_reflex_origin {ι : Type*} (F : Finset ι) (R : ι → Region)
    (regions : ∀ i ∈ F, IsRegion (R i))
    (h : reflexAt (component (closure (interior (⋂ i ∈ F, R i))) x) p) :
    (∀ i ∈ F, p ∈ interior (R i) ∨ reflexAt (R i) p) ∧ ∃ i ∈ F, reflexAt (R i) p :=
  region_reflex_regular_intersection F R regions (component_reflex isClosed_closure h)

end Lax610153Proofs
