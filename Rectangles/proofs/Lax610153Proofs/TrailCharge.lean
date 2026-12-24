import Lax610153Proofs.RefinedTablePricing
import Lax610153Proofs.GroupAdvance

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Groups Lax610153.Strips Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.Spines Lax610153.Combs Lax610153.SweepCharges Lax610153.Predecessor
open Lax610153.Versions (Record base)
open Lax610153.PlanarBags Lax610153.Extensions
open scoped Classical

open Lax610153.GroupSweep Lax610153.Levels Lax610153.RowAccounting Lax610153.SegmentTrees
variable {B : Cell} {A : Source B} {m s d r K : ℕ} {b : Record A m s}
variable {X : Sheet m s} {v : Fin m} {ι : Type} {S : ι → Segment} {V : Finset ι}


/-- Pay once for global exceptions, including contacts on closed
group boundaries, before charging individual prefixes. -/
theorem stopped_charge {k : Level S B m s} {C c : ℕ}
    (hm : 4 ≤ m) (hs : 4 ≤ s) (hr : 4096 ≤ r)
    (hc : 4 ≤ c) (cap : 48384*(base s)^m ≤ c) (pow : C = c^4)
    (group : r = C^8) (large : C^4 ≤ d) (h : presents k.book X) (v : Fin m)
    (price : limits S k.q.free k.A d) (input : Free S V B)
    (live : ∀ i ∈ V, (∃ j ∈ k.q.free, S j = S i) ∨
      ∃ j, protectedAt k.book X v j ∧ j.bar = S i) :
    ∃ U ⊆ V, ∃ F : Finset Region, F.card ≤ 2 * Q k.book X ∧
      Packed B S U (sweepLimit m s r) d F ∧
      ∃ j : ℕ, V.card-U.card ≤ 4*Q k.book X+j ∧
        C^4*j ≤ c*(d*Q k.book X) ∧ C^2*(4*Q k.book X+j) ≤ 2*c*(d*Q k.book X) := by
  subst r
  have sp : 0 < s := by omega
  have hd : 1 ≤ d := le_trans (by rw [pow]; exact pow_pos (pow_pos (by omega : 0 < c) 4) 4) large
  obtain ⟨groups,tiles,count,⟨J,nJ,okJ⟩,E,_,nE,okE⟩ :=
    grouped_version k.A.plan.size sp hd (show 1 ≤ C^8 by omega) h v k.recorded.valid.input price
  obtain ⟨T,origin,_,apart,reg,_⟩ := strip_tiles sp h v
  obtain ⟨L,nL,charges⟩ := strip_group_prefix_assigned sp h v T origin apart
  let bad := (J.image Rod.bar ∪ L.image Rod.bar) ∪ E.image S
  let U := V.filter fun i => S i ∉ bad
  have subU : U ⊆ V := Finset.filter_subset _ _
  have clean (i : ι) (hi : i ∈ U) : S i ∉ bad := (Finset.mem_filter.mp hi).2
  have noJ (i : ι) (hi : i ∈ U) (j : Rod) (eq : j.bar = S i) : j ∉ J ∧ j ∉ L := by
    constructor
    · exact fun mem => clean i hi (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j,mem,eq⟩)))
    · exact fun mem => clean i hi (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j,mem,eq⟩)))
  refine ⟨U,subU,groups.image tileUnion,Finset.card_image_le.trans count,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro P hP
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hP
      refine as_swept hm hs hd hr h v price (free_subset input subU) (tiles.small g hg).2
        (fun t ht => (origin t).mpr (tiles.origin g hg t ht)) origin
        (fun t ht => (reg t ht).1) apart charges ?_
      intro i hi
      rcases live i (subU hi) with free | ⟨j,p,eq⟩
      · exact Or.inl free
      exact Or.inr ⟨j,(noJ i hi j eq).2,p,eq⟩
    · intro P hp
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
      exact (tiles.whole g hg).2
    · simpa only [Finset.set_biUnion_finset_image] using tiles.cover
    · intro P hp R hR ne
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hR
      exact tiles.apart hg hf (fun eq => ne (congrArg tileUnion eq))
    · intro i hi
      rcases live i (subU hi) with ⟨j,free,eq⟩ | ⟨j,p,eq⟩
      · have out : j ∉ E := fun mem => clean i hi (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j,mem,eq⟩))
        obtain ⟨g,hg,inside⟩ := okE j free out
        exact ⟨_,Finset.mem_image_of_mem tileUnion hg,eq ▸ inside⟩
      · obtain ⟨g,hg,t,ht,inside⟩ := okJ j (noJ i hi j eq).1 p
        have sub : t ⊆ tileUnion g := Set.subset_iUnion₂_of_subset t ht Set.Subset.rfl
        exact ⟨_,Finset.mem_image_of_mem tileUnion hg,eq ▸ inside.trans (interior_mono sub)⟩
  · refine ⟨E.card,?_,separator_price hc cap pow large nE le_rfl⟩
    have total : (V.filter fun i => S i ∈ bad).card + U.card = V.card :=
      Finset.card_filter_add_card_filter_not _
    have size := (original_charges input bad).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          (Finset.card_image_le.trans nJ) (Finset.card_image_le.trans nL))) Finset.card_image_le))
    omega

end Lax610153Proofs
