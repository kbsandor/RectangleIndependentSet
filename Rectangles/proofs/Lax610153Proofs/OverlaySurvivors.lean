import Lax610153Proofs.SlabPersistence
import Lax610153Proofs.StripBudget
import Lax610153Proofs.StagePotential

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.TimeRanges Lax610153.Bands Lax610153.StripFamily Lax610153.CyclicStrip
open Lax610153.Strips Lax610153.StripSchedule Lax610153.RowAccounting
open Lax610153.BandRegions Lax610153.StripPrefixes Lax610153.PrefixOrder
open Lax610153.Versions (Record base)
open Lax610153.WholeStrips
open scoped Classical
variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s} {f g : Tick → Prop}

open Lax610153.Spines Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.Panels Lax610153.SweepCharges Lax610153.Levels Lax610153.Combs
variable {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ} {cuts : Index s → Finset ℝ}
open Lax610153.Slabs
variable {M : Finset Point} {G : ℕ} {L : Index s → Finset Region}
open Lax610153.Overlay Lax610153.SegmentTrees Lax610153.Schedules
variable {k l : Level S B m s} {Y : Sheet m s} {H : Memory}
open Lax610153.Versions (Initial)
open Lax610153.StripPolicy
variable {α : Type} [DecidableEq ι] [LinearOrder α]
variable {g : Rules ι} {policy : Policy S B m s α}
variable {ds : List ℕ} {total : ℕ} {visits : List (Level S B m s × Sheet m s)}

omit [DecidableEq ι] in
/-- At most one original input index can be lost per excluded segment. -/
theorem original_charges (input : Free S V B) (R : Finset Segment) :
    (V.filter (fun i => S i ∈ R)).card ≤ R.card := by
  let T := V.filter (fun i => S i ∈ R)
  have inj : Set.InjOn S (T : Set ι) := by
    intro i hi j hj eq
    by_contra diff
    have apart := input.separate (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 diff
    obtain ⟨p,hp⟩ := segment_nonempty (S i)
    exact Set.disjoint_left.mp apart hp (show p ∈ points (S j) from eq ▸ hp)
  have sub : T.image S ⊆ R := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  exact (Finset.card_image_of_injOn inj).symm.le.trans (Finset.card_le_card sub)

/-- One combined loss bound on the original input indices. Surviving
segments lie in a final strip and in each selected slab after every
later change of axes. The final task of isolating them remains. -/
theorem overlay_survivors (hs : 0 < s)
    (hist : TrailHistory g policy k X ds l Y total visits)
    (fin : (everMissing visits v).Finite) {stages : List (Stage ι s)}
    (parts : Partitions (k.q.free.image S) v G emptyMemory visits (d::ds) stages) :
    ∃ E ⊆ k.q.free, E.card ≤ (everMissing visits v).ncard + stripBudget visits (d::ds) stages ∧
      ∀ a ∈ k.q.free, a ∉ E →
        (∃ i ∈ members Y v, points (S a) ⊆ interior (zone l.A i)) ∧
        ∀ pre w post, stages = pre ++ w :: post →
          ∃ i ∈ w.strips, ∃ P ∈ w.slabs i, points (S a) ⊆ interior (laterImage post P) := by
  obtain ⟨R,size,safe⟩ := charge_stages parts
  obtain ⟨t,_,price,cost⟩ := terminal_budget hist parts
  obtain ⟨Z,cap,terminal⟩ :=
    final_strips hs (history_present hist (l,Y) (history_endpoints hist).2) price v
  let J := fin.toFinset.image Rod.bar
  let U := J ∪ (R ∪ Z)
  have limit : U.card ≤ (everMissing visits v).ncard + stripBudget visits (d::ds) stages := by
    rw [← cost,Set.ncard_eq_toFinset_card _ fin]
    exact (Finset.card_union_le J (R ∪ Z)).trans (Nat.add_le_add Finset.card_image_le
      ((Finset.card_union_le _ _).trans (Nat.add_le_add size cap)))
  refine ⟨_,Finset.filter_subset _ _,(original_charges k.recorded.valid.input U).trans limit,?_⟩
  intro a ha clear
  have good : S a ∉ U := fun mem => clear (Finset.mem_filter.mpr ⟨ha,mem⟩)
  simp only [U,Finset.mem_union,not_or] at good
  have clean : S a ∉ Rod.bar '' everMissing visits v := by
    rintro ⟨j,hj,eq⟩
    exact good.1 (Finset.mem_image.mpr ⟨j,fin.mem_toFinset.mpr hj,eq⟩)
  have all := all_slabs parts (history_segment hist ha) clean (safe _ good.2.1)
  exact ⟨terminal _ good.2.2 (history_terminal_segment hist ha clean),
    slab_persistence parts (Finset.mem_image_of_mem _ ha) all⟩

end Lax610153Proofs
