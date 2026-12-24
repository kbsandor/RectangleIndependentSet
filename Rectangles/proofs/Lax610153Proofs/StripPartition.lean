import Lax610153Proofs.WholeRows
import Lax610153Proofs.SweepCover
import Lax610153Proofs.SlabGrid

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

/-- We count the actual path and cyclic rows of this version once each. -/
theorem row_sum (hs : 0 < s) (h : presents r X) (v : Fin m) :
    ∑ i ∈ (members_finite h v).toFinset, rows i =
      (locations (X.paths v)).ncard + (slots (X.layers v)).ncard := by
  let U := (members_finite h v).toFinset
  have fp := (h.2 v).countable
  have fc := (slot_count (h.1.1 v) (family_caps hs h.1 v).2.1).1
  let V := (fp.toFinset).disjSum fc.toFinset
  let f : (Σ _ : Index s, ℕ) → (Strip × ℕ) ⊕ (Cycle s × ℕ)
    | ⟨.inl u,j⟩ => .inl (u,j)
    | ⟨.inr c,j⟩ => .inr (c,j)
  have inj : Function.Injective f := by
    rintro ⟨u | c,j⟩ ⟨w | b,k⟩ eq <;> simp [f] at eq <;>
      obtain ⟨rfl,rfl⟩ := eq <;> rfl
  have left (u : Strip) : (Sum.inl u : Index s) ∈ U ↔ u ∈ X.paths v := by
    simp [U,members]
  have right (c : Cycle s) : (Sum.inr c : Index s) ∈ U ↔ c ∈ (X.layers v).rings := by
    simp [U,members]
  have card : (U.sigma (fun i => Finset.range (rows i))).card = V.card := by
    apply Finset.card_bij (fun a _ => f a)
    · rintro ⟨u | c,j⟩ hj
      · have hx := Finset.mem_sigma.mp hj
        exact Finset.inl_mem_disjSum.mpr (fp.mem_toFinset.mpr
          ⟨(left u).mp hx.1,Nat.le_of_lt_succ (Finset.mem_range.mp hx.2)⟩)
      · have hx := Finset.mem_sigma.mp hj
        exact Finset.inr_mem_disjSum.mpr (fc.mem_toFinset.mpr
          ⟨(right c).mp hx.1,Finset.mem_range.mp hx.2⟩)
    · exact fun _ _ _ _ eq => inj eq
    · rintro (⟨u,j⟩ | ⟨c,j⟩) hj
      · have hx := fp.mem_toFinset.mp (Finset.inl_mem_disjSum.mp hj)
        exact ⟨⟨.inl u,j⟩, Finset.mem_sigma.mpr ⟨(left u).mpr hx.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le hx.2)⟩,rfl⟩
      · have hx := fc.mem_toFinset.mp (Finset.inr_mem_disjSum.mp hj)
        exact ⟨⟨.inr c,j⟩, Finset.mem_sigma.mpr ⟨(right c).mpr hx.1,
          Finset.mem_range.mpr hx.2⟩,rfl⟩
  rw [Set.ncard_eq_toFinset_card _ fp,Set.ncard_eq_toFinset_card _ fc]
  simpa only [Finset.card_sigma,Finset.card_range,V,Finset.card_disjSum] using card

theorem rows_le_Q (hs : 0 < s) (h : presents r X) (v : Fin m) :
    ∑ i ∈ (members_finite h v).toFinset, rows i ≤ Q r X := by
  rw [row_sum hs h]
  have le : (locations (X.paths v)).ncard + (slots (X.layers v)).ncard ≤
      totalRows X.layers X.paths :=
    Finset.single_le_sum (f := fun w => (locations (X.paths w)).ncard + (slots (X.layers w)).ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  exact le.trans (Nat.le_add_left _ _)

theorem strips_le_Q (hs : 0 < s) (h : presents r X) (v : Fin m) :
    (members X v).ncard ≤ Q r X := by
  rw [Set.ncard_eq_toFinset_card _ (members_finite h v)]
  apply le_trans _ (rows_le_Q hs h v)
  have le := Finset.sum_le_sum (s := (members_finite h v).toFinset)
    (f := fun _ => 1) (g := rows) (fun _ hi =>
      (row_data h ((members_finite h v).mem_toFinset.mp hi)).1)
  simpa using le

/-- The whole strips, including idle strips, partition the frame. -/
theorem whole_partition (h : presents r X) (v : Fin m) :
    (⋃ i ∈ members X v, zone A i) = boxSet B ∧
    (members X v).PairwiseDisjoint (fun i => interior (zone A i)) :=
  sweep_partition r _ (members_finite h v) whole
    (fun _ hi => whole_state h hi) (fun _ hi => ⟨_,whole_intervals h hi⟩) (whole_unique h v)

theorem whole_geometry (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v) :
    let k := (s+1)*(base s)^m
    IsRegion (zone A i) ∧ sides (zone A i) ≤ 32*(rows i)^2 ∧
    (∀ t u, portion A i t ⊆ portion A i u ∨ portion A i u ⊆ portion A i t) ∧
    (∀ t, IsRegion (portion A i t) ∧ sides (portion A i t) ≤ 32*k^2) ∧
    (∀ t u, IsRegion (between A i t u) ∧ sides (between A i t u) ≤ 128*k^2) := by
  have zoneData := sweep_complexity r (whole_state h hi) (whole_intervals h hi)
  have cut := (strip_intervals hs h hi).2
  refine ⟨zoneData.1,zoneData.2,?_,fun t => sweep_complexity r (prefix_state h hi t) (cut t),
    fun t u => slab_complexity r (prefix_state h hi t) (prefix_state h hi u) (cut t) (cut u)⟩
  have g := prefix_geometry hs h v (readAt i)
  apply (g ?_).1
  rcases hi with ⟨u,hu,rfl⟩ | ⟨c,hc,rfl⟩
  · exact Or.inl ⟨_,hu,rfl⟩
  · exact Or.inr ⟨_,hc,rfl⟩

end Lax610153Proofs
