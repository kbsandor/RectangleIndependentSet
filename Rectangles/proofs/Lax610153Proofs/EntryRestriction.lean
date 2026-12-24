import Lax610153Proofs.RegularClip
import Lax610153Proofs.ComponentReflex

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical

/-- Restricting an intersection to the component of one factor that
contains the base point preserves its component at that point. -/
theorem connected_component_restrict {α : Type*} [TopologicalSpace α]
    {A B : Set α} {x y : α} (inside : x ∈ A ∩ connectedComponentIn B y) :
    connectedComponentIn (A ∩ connectedComponentIn B y) x =
      connectedComponentIn (A ∩ B) x := by
  have sub : A ∩ connectedComponentIn B y ⊆ A ∩ B :=
    Set.inter_subset_inter_right _ (connectedComponentIn_subset _ _)
  refine Set.Subset.antisymm (connectedComponentIn_mono x sub) ?_
  have same := connectedComponentIn_eq inside.2
  have stay : connectedComponentIn (A ∩ B) x ⊆ connectedComponentIn B y := by
    rw [same]
    exact connectedComponentIn_mono x Set.inter_subset_right
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (sub inside))
    (fun _ h => ⟨(connectedComponentIn_subset _ _ h).1, stay h⟩)

private theorem clipped_interior_closed {S : Region} (closed : IsClosed S) :
    interior (closure (interior S)) = interior S :=
  Set.Subset.antisymm (interior_mono closed.closure_interior_subset)
    isOpen_interior.subset_interior_closure

/-- TeX lines 923–925. Clipping a slab to its entry component cannot
join distinct open components of the next intersection. -/
theorem entry_restriction {P Q H : Region} (hp : IsRegion P) (hq : IsRegion Q)
    (hH : IsRegion H) {x y : Point}
    (inside : x ∈ interior (closure (interior (P ∩ component H y))) ∩ interior Q) :
    closure (connectedComponentIn
      (interior (closure (interior (P ∩ component H y))) ∩ interior Q) x) =
      component (closure (interior (Q ∩ (P ∩ H)))) x := by
  have closedP := region_isClosed hp
  have closedH := region_isClosed hH
  have closedEntry : IsClosed (component H y) := isClosed_closure
  have kept : interior (closure (interior (P ∩ component H y))) ∩ interior Q =
      (interior Q ∩ interior P) ∩ connectedComponentIn (interior H) y := by
    rw [clipped_interior_closed (closedP.inter closedEntry), interior_inter,
      component_open_part closedH]
    ac_rfl
  have all : interior (closure (interior (Q ∩ (P ∩ H)))) =
      (interior Q ∩ interior P) ∩ interior H := by
    rw [clipped_interior_closed ((region_isClosed hq).inter (closedP.inter closedH)),
      interior_inter, interior_inter]
    ac_rfl
  rw [kept] at inside
  rw [kept, component, all]
  exact congrArg closure (connected_component_restrict inside)

/-- If the chosen slab lies in the current strip, clipping its entry
component against the next strip produces a component described by
the earlier slabs, the chosen slab, and the next strip. -/
theorem entry_restriction_indexed (F : Finset Region) {P Q Z : Region}
    (hp : IsRegion P) (hq : IsRegion Q) (hz : IsRegion Z)
    (prior : ∀ T ∈ F, IsRegion T) (sub : P ⊆ Z) (x y : Point) :
    let H := closure (interior (⋂ T ∈ insert Z F, T))
    let R := component H y
    x ∈ interior (closure (interior (P ∩ R))) ∩ interior Q →
    closure (connectedComponentIn (interior (closure (interior (P ∩ R))) ∩ interior Q) x) =
      component (closure (interior (⋂ T ∈ insert Q (insert P F), T))) x := by
  dsimp only
  let H := closure (interior (⋂ T ∈ insert Z F, T))
  let R := component H y
  let B := ⋂ T ∈ F, T
  change x ∈ interior (closure (interior (P ∩ R))) ∩ interior Q → _
  have regH : IsRegion H := clip_family (insert Z F) id (fun T hT => by
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact hz
    · exact prior T hT) ⟨Z, Finset.mem_insert_self _ _⟩
  have oldClosed : IsClosed B := isClosed_biInter fun T hT => region_isClosed (prior T hT)
  have eqH : interior H = interior Z ∩ interior B := by
    change interior (closure (interior (⋂ T ∈ insert Z F, T))) = _
    rw [Finset.set_biInter_insert]
    change interior (closure (interior (Z ∩ B))) = _
    rw [clipped_interior_closed ((region_isClosed hz).inter oldClosed), interior_inter]
  have eqP : interior (P ∩ H) = interior (P ∩ B) := by
    have within : interior P ∩ interior Z = interior P :=
      Set.inter_eq_left.mpr (interior_mono sub)
    rw [interior_inter, eqH, ← Set.inter_assoc, within, interior_inter]
  intro inside
  rw [entry_restriction hp hq regH inside]
  simp only [Finset.set_biInter_insert, interior_inter]
  rw [show interior P ∩ interior H = interior P ∩ interior B from by
    simpa only [interior_inter] using eqP]

end Lax610153Proofs
