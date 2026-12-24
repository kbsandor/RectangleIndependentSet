import Lax610153.CyclicStrip
import Lax610153Proofs.ComposeBands

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Copies
open Lax610153.Bands Lax610153.ItineraryWindows Lax610153.Returns Lax610153.CyclicStrip

variable {s : ℕ} {C : Cycle s} {W : Set ℝ} {F : Lax610153.Walks.System}

private theorem arc_transport_on (ca : carries C W F) (mf : PartialMatching F)
    {D : Set Tick} (sub : D ⊆ part C W) (a b : Tick) :
    arc (transport C W F) D a b ↔ moved F (arc C D) a b := by
  constructor
  · rintro ⟨x, hx, i, hi, y, hy, j, hj, step, rfl, rfl⟩
    exact ⟨_, _, (ca i hi x (sub hx)).1, (ca j hj y (sub hy)).2,
      x, hx, i, hi, y, hy, j, hj, step, rfl, rfl⟩
  · rintro ⟨_, _, depart, arrive, x, hx, i, hi, y, hy, j, hj, step, rfl, rfl⟩
    have first := mate_match mf depart
    have second := mf.1 _ _ _ (ca j hj y (sub hy)).2 arrive
    exact ⟨x, hx, i, hi, y, hy, j, hj, step, first, second⟩

private theorem edges_transport_on (ca : carries C W F) (mf : PartialMatching F)
    {D : Set Tick} (sub : D ⊆ part C W) :
    edges (transport C W F) D = moved F (edges C D) := by
  funext a b
  apply propext
  constructor
  · rintro (forwards | backwards)
    · obtain ⟨x, y, hx, hy, e⟩ := (arc_transport_on ca mf sub a b).mp forwards
      exact ⟨x, y, hx, hy, Or.inl e⟩
    · obtain ⟨x, y, hx, hy, e⟩ := (arc_transport_on ca mf sub b a).mp backwards
      exact ⟨y, x, hy, hx, Or.inr e⟩
  · rintro ⟨x, y, hx, hy, e | e⟩
    · exact Or.inl ((arc_transport_on ca mf sub a b).mpr ⟨x, y, hx, hy, e⟩)
    · exact Or.inr ((arc_transport_on ca mf sub b a).mpr ⟨y, x, hy, hx, e⟩)

/-- Transfer commutes with every formal edge of the retained strip. -/
theorem edges_transport (ca : carries C W F) (mf : PartialMatching F) :
    edges (transport C W F) (transport C W F).base = moved F (edges C (part C W)) :=
  edges_transport_on ca mf Set.Subset.rfl

/-- Transfer commutes with the protected edges in all blocks of the window. -/
theorem guard_transport (whole : wholePart C W) (ca : carries C W F) (mf : PartialMatching F) :
    guard (transport C W F) =
      moved F (fun a b => ∃ z ∈ W, edges C (part C (block C.h C.num s C.shift z)) a b) := by
  have baseTimes : time '' part C W = W := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro ht
      obtain ⟨x, hx, eq⟩ := whole.2.2.1 ht
      exact ⟨x, ⟨hx, show time x ∈ W from eq.symm ▸ ht⟩, eq⟩
  have keptBlock {z : ℝ} (hz : z ∈ W) :
      part C (block C.h C.num s C.shift z) ⊆ part C W :=
    fun _ hx => ⟨hx.1, whole.2.2.2 z hz hx.2⟩
  have sameBlock {z : ℝ} (hz : z ∈ W) :
      part (transport C W F) (block C.h C.num s C.shift z) =
        part C (block C.h C.num s C.shift z) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, hx.2⟩
    · intro hx
      exact ⟨keptBlock hz hx, hx.2⟩
  funext a b
  apply propext
  change (∃ z ∈ time '' part C W, edges (transport C W F)
    (part (transport C W F) (block C.h C.num s C.shift z)) a b) ↔
      moved F (fun a b => ∃ z ∈ W, edges C (part C (block C.h C.num s C.shift z)) a b) a b
  rw [baseTimes]
  constructor
  · rintro ⟨z, hz, e⟩
    rw [sameBlock hz, edges_transport_on ca mf (keptBlock hz)] at e
    obtain ⟨x, y, hx, hy, edge⟩ := e
    exact ⟨x, y, hx, hy, z, hz, edge⟩
  · rintro ⟨x, y, hx, hy, z, hz, e⟩
    refine ⟨z, hz, ?_⟩
    rw [sameBlock hz, edges_transport_on ca mf (keptBlock hz)]
    exact ⟨x, y, hx, hy, e⟩

/-- Both copies at a transported position have preimages at its old row. -/
theorem transport_position (ca : carries C W F) {a : Tick}
    (ha : occupies (transport C W F) (transport C W F).base a) :
    ∃ x, occupies C (part C W) x ∧ F x a := by
  obtain ⟨u, hu, i, hi, pos⟩ := ha
  have copied := ca i hi u hu
  change (mate F (C.row i u)).1 = a.1 at pos
  by_cases copy : (mate F (C.row i u)).2 = a.2
  · have target := Prod.ext pos copy
    exact ⟨C.row i u, ⟨u, hu, i, hi, rfl⟩, target ▸ copied.1⟩
  · have target : other (mate F (C.row i u)) = a :=
      Prod.ext pos (Bool.eq_not_of_ne (Ne.symm copy)).symm
    exact ⟨other (C.row i u), ⟨u, hu, i, hi, rfl⟩, target ▸ copied.2⟩

end Lax610153Proofs
