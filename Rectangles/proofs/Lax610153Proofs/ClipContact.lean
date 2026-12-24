import Lax610153Proofs.ComponentReflex

/-!
# A proper component cut has contact with the clipping frontier
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions

private theorem component_closure_inside {U : Region} {x p : Point}
    (hx : x ∈ U) (hp : p ∈ U) (close : p ∈ closure (connectedComponentIn U x)) :
    p ∈ connectedComponentIn U x := by
  let C := connectedComponentIn U x
  have pc : IsPreconnected C := isPreconnected_connectedComponentIn
  have extend : IsPreconnected (insert p C) := pc.subset_closure (Set.subset_insert _ _)
    (Set.insert_subset_iff.mpr ⟨close, subset_closure⟩)
  exact extend.subset_connectedComponentIn
    (Set.mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (Set.insert_subset_iff.mpr ⟨hp, connectedComponentIn_subset _ _⟩) (Set.mem_insert _ _)

theorem clip_contact {P Q : Region} {x : Point} (hx : x ∈ interior P ∩ interior Q) :
    let C := connectedComponentIn (interior P ∩ interior Q) x
    let D := connectedComponentIn (interior Q) x
    C = D ∨ (frontier P ∩ interior Q ∩ closure C).Nonempty := by
  intro C D
  by_cases hit : (frontier P ∩ interior Q ∩ closure C).Nonempty
  · exact Or.inr hit
  left
  have cSub : C ⊆ D := connectedComponentIn_mono x Set.inter_subset_right
  have dSub : D ⊆ interior Q := connectedComponentIn_subset _ _
  have cOpen : IsOpen C := (isOpen_interior.inter isOpen_interior).connectedComponentIn
  have xC : x ∈ C := mem_connectedComponentIn hx
  have closeSub : closure C ⊆ closure P := closure_mono
    ((connectedComponentIn_subset _ _).trans (Set.inter_subset_left.trans interior_subset))
  have closeInside : closure C ∩ D ⊆ C := by
    rintro p ⟨pClose, pD⟩
    have pQ := dSub pD
    have pP : p ∈ interior P := by
      by_contra no
      exact hit ⟨p, ⟨⟨closeSub pClose, no⟩, pQ⟩, pClose⟩
    exact component_closure_inside hx ⟨pP, pQ⟩ pClose
  exact Set.Subset.antisymm cSub
    (IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn cOpen
      ⟨x, cSub xC, xC⟩ closeInside)

end Lax610153Proofs
