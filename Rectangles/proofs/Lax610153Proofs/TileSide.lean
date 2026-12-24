import Lax610153.Banks
import Lax610153Proofs.Classification

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {i : Rod}

private def projection (R : Cell) (v : Bool) : Interval ℝ :=
  if v then R.x else R.y

private theorem coord_mem_projection {p : Point} (hp : p ∈ boxSet R) (v : Bool) :
    coord p v ∈ Set.Icc (projection R v).lo (projection R v).hi := by
  cases v
  · exact hp.2
  · exact hp.1

private theorem corner_projection (d : Dir) (v : Bool) :
    coord (corner R d) v = edge (projection R v) (sign d v) := by
  cases v <;> rfl

private theorem projection_proper (ht : proper R) (v : Bool) :
    (projection R v).lo < (projection R v).hi := by
  cases v
  · exact ht.2
  · exact ht.1

private theorem carrier_level {j : Rod} {p : Point} (hp : p ∈ extended j E) :
    j.bar.level = coord p j.bar.vertical := by
  obtain ⟨x, rfl⟩ := extended_line hp
  cases hv : j.bar.vertical <;> simp [along, coord, hv]

private theorem matching_spine (m : SpinesOf D M) (hi : i ∈ M) {j : Rod}
    (hj : j ∈ D) (lab : j.label = i.label) (dir : j.bar.vertical = i.bar.vertical) :
    j = i := by
  obtain ⟨k, hk, jk, h⟩ := m.tooth j hj
  have eq := m.labels hk hi (jk.symm.trans lab)
  subst k
  exact h.resolve_right (fun ne => ne dir)

private theorem interval_side {I : Interval ℝ} {a b : ℝ} (hI : I.lo < I.hi)
    (d : Bool) (he : edge I d ∈ Set.Ioo a b) :
    ∃ t ∈ Set.Ioo a b, t ∈ Set.Ioo I.lo I.hi := by
  cases d
  · change a < I.hi ∧ I.hi < b at he
    have lo : max I.lo a < I.hi := max_lt hI he.1
    refine ⟨(max I.lo a + I.hi) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [le_max_right I.lo a]
    · linarith [he.2]
    · linarith [le_max_left I.lo a]
    · linarith
  · change a < I.lo ∧ I.lo < b at he
    have hi : I.lo < min I.hi b := lt_min hI he.2
    refine ⟨(I.lo + min I.hi b) / 2, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [he.1]
    · linarith [min_le_right I.hi b]
    · linarith
    · linarith [min_le_left I.hi b]

/-- A tile carrying a comb label is on one closed side of that comb's spine line. -/
theorem tile_spine_side (c : Plan B D M E F L) (hr : R ∈ F) (hi : i ∈ M)
    (lab : some i.label ∈ labelsOf (L R)) : splitSide i R := by
  have tile := (c.tiles R).mp hr
  obtain ⟨d, hd⟩ := lab
  have both := corner_carriers tile (c.labels R tile) d
  obtain ⟨j, hj, jl, jp⟩ : ∃ j ∈ D, j.label = i.label ∧ corner R d ∈ extended j E := by
    rcases hd with eq | eq
    · have a := both.1
      rw [← eq] at a
      obtain ⟨j, hj, _, jl, jp⟩ := a
      exact ⟨j, hj, jl, jp⟩
    · have a := both.2
      rw [← eq] at a
      obtain ⟨j, hj, _, jl, jp⟩ := a
      exact ⟨j, hj, jl, jp⟩
  have outside : i.bar.level ∉ Set.Ioo (projection R i.bar.vertical).lo
      (projection R i.bar.vertical).hi := by
    by_cases parallel : j.bar.vertical = i.bar.vertical
    · have eq := matching_spine c.spines hi hj jl parallel
      subst j
      rw [carrier_level jp, corner_projection d i.bar.vertical]
      cases sign d i.bar.vertical <;> simp [edge]
    have opposite : j.bar.vertical = !i.bar.vertical := by
      cases ix : i.bar.vertical <;> cases jx : j.bar.vertical <;> simp_all
    have base := c.diagram.base i (c.spines.sub hi) j hj jl.symm (Ne.symm parallel)
    rw [carrier_level jp, opposite, corner_projection d (!i.bar.vertical)] at base
    obtain ⟨s, hs, ht⟩ := interval_side (projection_proper tile.size (!i.bar.vertical)) _ base
    intro inside
    have pt : along i.bar s ∈ openBox R := by
      cases iv : i.bar.vertical
      · simp only [projection, iv, Bool.not_false, Bool.false_eq_true,
          if_true, if_false] at ht inside
        simpa [along, iv, openBox] using And.intro ht inside
      · simp only [projection, iv, Bool.not_true, Bool.false_eq_true,
          if_true, if_false] at ht inside
        simpa [along, iv, openBox] using And.intro inside ht
    have wall : along i.bar s ∈ walls B D E :=
      Or.inl (Or.inr (Set.mem_iUnion₂.mpr
        ⟨i, c.spines.sub hi, along_mem.mpr ⟨hs.1.le, hs.2.le⟩⟩))
    exact Set.disjoint_left.mp tile.empty pt wall
  by_cases left : i.bar.level ≤ (projection R i.bar.vertical).lo
  · exact Or.inl fun p hp => left.trans (coord_mem_projection hp i.bar.vertical).1
  · have right : (projection R i.bar.vertical).hi ≤ i.bar.level := by
      by_contra bad
      exact outside ⟨lt_of_not_ge left, lt_of_not_ge bad⟩
    exact Or.inr fun p hp => (coord_mem_projection hp i.bar.vertical).2.trans right

end Lax610153Proofs
