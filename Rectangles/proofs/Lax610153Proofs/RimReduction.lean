import Lax610153Proofs.EntryPath
import Lax610153Proofs.RimDepth
import Lax610153Proofs.BagBranches

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.Spines Lax610153.Rim Lax610153.SegmentTrees

open Lax610153.PlanarBags

def rimWidth (u g : ℕ) := 6*(u + 3*(3*(u+8)+g+1)*u)^2

/-- Given the planar bag construction, complete the tiling, bound the
root depth, partition the original leaves, and charge each boundary. -/
theorem rim_of_tile_bags (bags : TileBags) (u g : ℕ) : RimBound u g (rimWidth u g) := by
  intro P V p price finite nonempty cover apart tile miss
  let W := finite.toFinset
  have eq : (W : Set Region) = V := finite.coe_toFinset
  have union : tileUnion W = P := by
    unfold tileUnion
    simpa only [W,Set.Finite.mem_toFinset] using cover
  have part : (W : Set Region).PairwiseDisjoint interior := eq ▸ apart
  have regular (T) (h : T ∈ W) := (tile T (finite.mem_toFinset.mp h)).1
  have good (T) (h : T ∈ W) := (tile T (finite.mem_toFinset.mp h)).2
  obtain ⟨B,A,full⟩ := rim_complete p W union part (fun T h => ⟨regular T h,(good T h).1⟩)
  have limit : (misses P (W : Set Region)).ncard ≤ g := by rw [eq]; exact miss
  obtain ⟨D,r,sub,tree,depth⟩ := rim_depth full g limit
  obtain ⟨N,T,bag,_,decomp,assigned,size⟩ :=
    bags B _ full.frame full.cover full.apart full.regular D r _ sub tree depth
  choose home atHome using assigned
  let vertex (R : Region) : ↥(A ∪ W : Finset Region) :=
    if h : R ∈ W then ⟨R,Finset.mem_union_right _ h⟩ else r
  have value {R} (h : R ∈ W) : (vertex R).val = R := by simp [vertex,h]
  have inj : Set.InjOn vertex (W : Set Region) := by
    intro R hR Q hQ same
    exact (value hR).symm.trans ((congrArg Subtype.val same).trans (value hQ))
  have physical (R) (hR : R ∈ W) (Q) (hQ : Q ∈ W) (ne : R ≠ Q)
      (touch : ∃ e : Segment, points e ⊆ R ∩ Q) :
      (tileGraph (A ∪ W)).Adj (vertex R) (vertex Q) := by
    refine ⟨fun same => ne (inj hR hQ same),?_⟩
    rw [value hR,value hQ]
    exact touch
  let k := 3*(3*(sides P+8)+g+1)
  have ne : W.Nonempty := by
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,finite.mem_toFinset.mpr hx⟩
  have peeling : BagPeeling W k W :=
    bag_branches decomp.tree (home ∘ vertex) W (by unfold k; omega) ne
      (fun x U le stable => bag_branch_support decomp W U le vertex inj home
        (fun _ _ => atHome _) physical x (size x) stable)
  have result := bag_peeling_region_tree p regular union part (u := u)
    (fun Q hQ => (good Q hQ).2) peeling
  rw [union,eq] at result
  refine widen_tree result ?_
  unfold k rimWidth
  gcongr

end Lax610153Proofs
