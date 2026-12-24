import Lax610153Proofs.LayeredCut
import Lax610153Proofs.LayeredTiles
import Lax610153Proofs.BagBalanceGroups
import Lax610153Proofs.StripTile
import Lax610153Proofs.GroupEdgeConnected
import Lax610153Proofs.GroupEdgeSurvival
import Lax610153Proofs.BagPeeling

/-! Section 4.3. Groups are finite families of the actual
component regions. The free charge counts a union over removed tiles
and retains original indices even for repeated point contacts. -/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Groups Lax610153.Strips Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Spines Lax610153.Combs Lax610153.SweepCharges Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.PlanarBags Lax610153.Extensions
open scoped Classical

variable {B : Cell} {A : Source B} {m s d r : ℕ} {b : Record A m s}
variable {X : Sheet m s} {v : Fin m} {ι : Type} {S : ι → Segment} {F : Finset ι}

/-- A separator for every subset of a completed tiling. -/
theorem tile_balanced_cut (V : Finset Region) (size : proper B)
    (cover : (⋃ T ∈ V, T) = boxSet B) (apart : (V : Set Region).PairwiseDisjoint interior)
    (reg : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T))
    (U : Finset ↥V) (ne : U.Nonempty) : Nonempty (BalancedCut (tileGraph V) 8 U) := by
  obtain ⟨N,T,bag,level,fin,dec,assign,jump,width⟩ := layered_tile_bags V size cover apart reg
  exact layered_balanced_cut dec assign level jump width U ne

/-- The separator corollary for a geometric tiling. No abstract
planarity witness, triangulation or separator hypothesis is needed. -/
theorem tile_separator (V : Finset Region) (size : proper B)
    (cover : (⋃ T ∈ V, T) = boxSet B) (apart : (V : Set Region).PairwiseDisjoint interior)
    (reg : ∀ T ∈ V, IsRegion T ∧ IsConnected (interior T))
    (hr : 1 ≤ r) : Lax610153.TileGroups.Separated V r := by
  have split := connected_separator_groups (G := tileGraph V)
    hr (fun W hw => tile_balanced_cut V size cover apart reg W (Finset.card_pos.mp (by omega)))
  rw [show (Finset.univ : Finset ↥V).card = V.card by simp] at split
  exact split

private noncomputable def groupTiles {V : Finset Region} (g : Finset ↥V) := g.image Subtype.val

private theorem groupTiles_subset {V : Finset Region} (g : Finset ↥V) : groupTiles g ⊆ V := by
  intro T ht
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
  exact x.property

private theorem groupTiles_union {V : Finset Region} (g : Finset ↥V) :
    tileUnion (groupTiles g) = ⋃ a ∈ g, a.val := by
  ext p
  simp only [tileUnion,groupTiles,Set.mem_iUnion₂,Finset.mem_image]
  constructor
  · rintro ⟨t,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a.val,⟨a,ha,rfl⟩,h⟩

/-- A grouping of one sheet's actual strip components. -/
structure TiledVersion (A : Source B) (X : Sheet m s) (v : Fin m) (r : ℕ)
    (groups : Finset (Finset Region)) : Prop where
  origin : ∀ g ∈ groups, ∀ T ∈ g,
    ∃ i ∈ members X v, ∃ x ∈ interior (zone A i), component (zone A i) x = T
  regular : ∀ g ∈ groups, ∀ T ∈ g, IsRegion T ∧ IsConnected (interior T)
  tiles : ∀ g ∈ groups, (g : Set Region).PairwiseDisjoint interior
  small : ∀ g ∈ groups, g.Nonempty ∧ g.card ≤ r
  whole : ∀ g ∈ groups, IsRegion (tileUnion g) ∧ IsConnected (interior (tileUnion g))
  cover : (⋃ g ∈ groups, tileUnion g) = boxSet B
  apart : (groups : Set (Finset Region)).PairwiseDisjoint (fun g => interior (tileUnion g))

private theorem tile_loss_bound {K Q U R Z : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (cr : (R : ℝ) ≤ 48 * (Z : ℝ) / √(r : ℝ))
    (cz : Z ≤ 2 * Q) (u : U ≤ R * (168 * (d+2) * K)) :
    (U : ℝ) ≤ ((48384 * (K:ℝ)) / √(r:ℝ)) * (d * (Q:ℝ)) := by
  have d3 : d+2 ≤ 3*d := by omega
  calc
    _ ≤ (R:ℝ) * (168 * (d + 2) * (K:ℝ)) := by exact_mod_cast u
    _ ≤ (48 * (2*(Q:ℝ)) / √(r:ℝ)) * (168 * (3*(d:ℝ)) * K) := by
      gcongr
      · exact cr.trans (by gcongr; exact_mod_cast cz)
      · exact_mod_cast d3
    _ = _ := by ring

/-- The separator bound, allocation of connected groups, and loss on
their boundaries derived at one stopped version. -/
theorem grouped_version (size : proper B) (hs : 0 < s) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (h : presents b X) (v : Fin m) (free : Free S F B) (price : limits S F A d) :
    ∃ groups : Finset (Finset Region), TiledVersion A X v r groups ∧
      groups.card ≤ 2 * Q b X ∧
      (∃ J : Finset Rod, J.card ≤ 2 * Q b X ∧
        ∀ j ∉ J, protectedAt b X v j → ∃ g ∈ groups, ∃ T ∈ g,
          points j.bar ⊆ interior T) ∧
      ∃ E ⊆ F,
        (E.card : ℝ) ≤ ((48384 * (((base s)^m:ℕ):ℝ)) / √(r:ℝ)) * (d * (Q b X:ℝ)) ∧
        ∀ i ∈ F, i ∉ E → ∃ g ∈ groups, points (S i) ⊆ interior (tileUnion g) := by
  obtain ⟨V,origin,cover,apart,reg,card⟩ := strip_tiles hs h v
  obtain ⟨R,U,cost,allU,ds,data,count⟩ := tile_separator V size cover apart reg hr
  have all (a : ↥V) : ∃ g ∈ U, a ∈ g := by
    have hit : a ∈ U.biUnion id := by rw [allU]; simp
    exact Finset.mem_biUnion.mp hit
  have each (T : Region) (ht : T ∈ V) : ∃ g ∈ U.image groupTiles, T ∈ g := by
    obtain ⟨g,hg,hit⟩ := all ⟨T,ht⟩
    exact ⟨_,Finset.mem_image_of_mem _ hg,Finset.mem_image_of_mem _ hit⟩
  have sub (g : Finset Region) (hg : g ∈ U.image groupTiles) : g ⊆ V := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
    exact groupTiles_subset a
  have regular : ∀ T ∈ V, IsRegion T := fun t ht => (reg t ht).1
  refine ⟨U.image groupTiles,?_, Finset.card_image_le.trans (count.trans card),?_,?_⟩
  · refine ⟨fun g hg t ht => (origin t).mp (sub g hg ht),
      fun g hg t ht => reg t (sub g hg ht),
      fun g hg _ ht _ hu ne => apart (sub g hg ht) (sub g hg hu) ne,?_,?_,?_,?_⟩
    · intro g hg
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      exact ⟨(data a ha).1.image _, Finset.card_image_le.trans (data a ha).2.1⟩
    · intro g hg
      refine ⟨tileUnion_region _ (fun t ht => regular t (sub g hg ht)),?_⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      rw [groupTiles_union]
      exact group_interior_connected size reg apart a (data a ha).2.2.1
    · rw [← cover]
      ext p
      simp only [tileUnion,Set.mem_iUnion₂]
      constructor
      · rintro ⟨g,hg,t,ht,hp⟩
        exact ⟨t,sub g hg ht,hp⟩
      · rintro ⟨t,ht,hp⟩
        obtain ⟨g,hg,hit⟩ := each t ht
        exact ⟨g,hg,t,hit,hp⟩
    · intro g hg g' hg' diff
      refine tileUnion_disjoint_interiors regular apart (sub g hg) (sub g' hg') ?_
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp hg'
      refine Finset.disjoint_left.mpr ?_
      intro t ht ht'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y,hy,e⟩ := Finset.mem_image.mp ht'
      have eq : y = x := Subtype.ext e
      subst y
      exact Finset.disjoint_left.mp (ds ha ha' (fun same => diff (congrArg groupTiles same))) hx hy
  · obtain ⟨J,countJ,safe⟩ := strip_tile_assigned hs h v
    refine ⟨J,countJ,?_⟩
    intro j hj p
    obtain ⟨i,hi,x,hx,hit⟩ := safe j hj p
    obtain ⟨g,hg,mem⟩ := each _ ((origin _).mpr ⟨i,hi,x,hx,rfl⟩)
    exact ⟨g,hg,_,mem,hit⟩
  · have losses (a : ↥V) (_ : a ∈ R) :
        ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ 168 * (d+2) * (base s)^m ∧
          ∀ i ∈ F, (points (S i) ∩ frontier a.val).Nonempty → i ∈ J := by
      obtain ⟨j,hj,x,_,eq⟩ := (origin a.val).mp a.property
      rw [← eq]
      obtain ⟨J,subJ,cJ,safe⟩ := strip_tile_free (x := x) h hj price
      exact ⟨J,subJ,cJ.trans (Nat.mul_le_mul_left _ (strip_intervals hs h hj).1),safe⟩
    obtain ⟨E,subE,cE,safe⟩ := group_boundary_survivors regular cover apart R U all
      (fun g hg => (data g hg).2.2.2) free losses
    refine ⟨E,subE,tile_loss_bound hd hr cost card cE,?_⟩
    intro i hi out
    obtain ⟨a,ha,hit⟩ := safe i hi out
    exact ⟨_,Finset.mem_image_of_mem _ ha,by rw [groupTiles_union]; exact hit⟩

end Lax610153Proofs
