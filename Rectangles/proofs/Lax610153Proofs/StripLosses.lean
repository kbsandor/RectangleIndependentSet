import Lax610153Proofs.AssignedSides
import Lax610153Proofs.FreeBands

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

private def assignedIn (r : Record A m s) (i : Index s) (j : Rod) :=
  ∃ k ∈ A.M, ∃ C ∈ A.U, ∃ D ∈ A.U,
    ∃ w ∈ carried A.M A.E C, ∃ u ∈ carried A.M A.E D,
      w.tip = ⟨j,true⟩ ∧ u.tip = ⟨j,false⟩ ∧
        togetherAt (readAt i) (eventCopy A r.R C k w) (eventCopy A r.R D k u)

private theorem assigned_index (h : presents r X) {j : Rod} (rep : protectedAt r X v j) :
    ∃ i ∈ members X v, assignedIn r i j := by
  obtain ⟨k,hk,_,C,hc,D,hd,w,hw,u,hu,tw,tu,sync⟩ := assigned_event h v rep
  rcases sync with ⟨p,hp,ev⟩ | ⟨c,hc',ev⟩
  · exact ⟨.inl p,Or.inl ⟨p,hp,rfl⟩,k,hk,C,hc,D,hd,w,hw,u,hu,tw,tu,ev⟩
  · exact ⟨.inr c,Or.inr ⟨c,hc',rfl⟩,k,hk,C,hc,D,hd,w,hw,u,hu,tw,tu,ev⟩

private theorem assigned_one (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v)
    (cuts : Index s → Finset ℝ) :
    ∃ J : Finset Rod, J.card ≤ 2*(rows i + (s+1)*(base s)^m * (cuts i).card) ∧
      ∀ j ∉ J, assignedIn r i j → followsCuts A cuts i j.bar := by
  let k := (s+1)*(base s)^m
  obtain ⟨U,num,inner⟩ := assigned_sides r (whole_state h hi) (whole_intervals h hi)
  have perCut (t : ℝ) (_ht : t ∈ cuts i) :
      ∃ L : Finset Rod, L.card ≤ 2*k ∧
        ∀ j ∉ L, assignedIn r i j → respects j.bar (portion A i t) := by
    obtain ⟨L,count,sep⟩ := assigned_sides r (prefix_state h hi t) ((strip_intervals hs h hi).2 t)
    refine ⟨L,count,?_⟩
    rintro j hj ⟨sp,hsp,C,hc,D,hd,w,hw,u,hu,tw,tu,ev⟩
    have side := sep j hj sp hsp C hc D hd w hw u hu tw tu (ev.2 t)
    exact (Classical.em (readAt i t (eventCopy A r.R C sp w))).imp side.1 side.2
  obtain ⟨L,bound,strict⟩ := collect_fixed (cuts i) (2*k)
    (fun t j => assignedIn r i j → respects j.bar (portion A i t)) perCut
  refine ⟨U ∪ L, (Finset.card_union_le _ _).trans ((Nat.add_le_add num bound).trans ?_),?_⟩
  · unfold k
    exact le_of_eq (by ring)
  intro j outside positioned
  have ok : ¬(j ∈ U ∨ j ∈ L) := mt Finset.mem_union.mpr outside
  refine ⟨?_,fun t ht => strict j (fun a => ok (Or.inr a)) t ht positioned⟩
  obtain ⟨sp,hsp,C,hc,D,hd,w,hw,u,hu,tw,tu,⟨t,entered⟩,ev⟩ := positioned
  have both := whole_read h hi
  have first := (both _).mpr ⟨t,entered⟩
  have second := (both _).mpr ⟨t,(ev t).mp entered⟩
  exact (inner j (fun a => ok (Or.inl a)) sp hsp C hc D hd w hw u hu tw tu
    (iff_of_true first second)).1 first

private theorem free_one (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v)
    (price : limits S V A d) (cuts : Index s → Finset ℝ) :
    ∃ J : Finset ι, J.card ≤ 168*(d+2)*(rows i + (s+1)*(base s)^m * (cuts i).card) ∧
      ∀ b ∉ J, b ∈ V → Disjoint (points (S b)) (zone A i) ∨
        (followsCuts A cuts i (S b) ∧ ∃ j < rows i, points (S b) ⊆ interior (span A (atRow i j))) := by
  let k := (s+1)*(base s)^m
  let W := atRow i '' (Finset.range (rows i) : Set ℕ)
  have fin : W.Finite := (Finset.finite_toSet _).image _
  have size : W.ncard ≤ rows i := (Set.ncard_image_le (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset, Finset.card_range])
  have band : ∀ I ∈ W, Band I := by
    rintro _ ⟨j, hj, rfl⟩
    exact ((row_data h hi).2 j (Finset.mem_range.mp hj)).1
  have cover : ∀ a, whole i a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1 := by
    intro a
    constructor
    · rintro ⟨j,hj,x,hx,e⟩
      exact ⟨_,⟨j,Finset.mem_range.mpr hj,rfl⟩,x,hx,e⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,x,hx,e⟩
      exact ⟨j,Finset.mem_range.mp hj,x,hx,e⟩
  obtain ⟨U,num,inner⟩ := free_bands r price (whole_state h hi) fin band cover
  obtain ⟨L,bound,strict⟩ := collect_fixed (cuts i) (168*(d+2)*k)
    (fun t b => b ∈ V → respects (S b) (portion A i t))
    (fun t _ => free_sides r price (prefix_state h hi t) ((strip_intervals hs h hi).2 t))
  refine ⟨U ∪ L,(Finset.card_union_le _ _).trans
    ((Nat.add_le_add (num.trans (Nat.mul_le_mul_left _ size)) bound).trans ?_),?_⟩
  · unfold k
    exact le_of_eq (by ring)
  intro b away hb
  have ok : ¬(b ∈ U ∨ b ∈ L) := mt Finset.mem_union.mpr away
  rcases (inner b (fun a => ok (Or.inl a)) hb).1 with no | ⟨_,⟨j,hj,rfl⟩,yes,sub⟩
  · exact Or.inl no
  exact Or.inr ⟨⟨yes.trans (interior_mono sub),
    fun t ht => strict b (fun a => ok (Or.inr a)) t ht hb⟩, j,Finset.mem_range.mp hj,yes⟩

theorem sum_strip_charges {β : Type} (hs : 0 < s) (h : presents r X) (v : Fin m)
    (cuts : Index s → Finset ℝ) (c : ℕ) (safe : Index s → β → Prop)
    (each : ∀ i ∈ members X v, ∃ J : Finset β,
      J.card ≤ c*(rows i + (s+1)*(base s)^m * (cuts i).card) ∧ ∀ b ∉ J, safe i b) :
    ∃ J : Finset β,
      J.card ≤ c*(Q r X + (s+1)*(base s)^m * cutCount (members_finite h v).toFinset cuts) ∧
      ∀ b ∉ J, ∀ i ∈ members X v, safe i b := by
  have finite := members_finite h v
  obtain ⟨J,size,ok⟩ := collect_charges finite.toFinset
    (fun i => c*(rows i + (s+1)*(base s)^m * (cuts i).card)) safe
    (fun i hi => each i (finite.mem_toFinset.mp hi))
  refine ⟨J,size.trans ?_,fun b hb i hi => ok b hb i (finite.mem_toFinset.mpr hi)⟩
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (rows_le_Q hs h v) _)

theorem strip_losses (hs : 0 < s) (h : presents r X) (v : Fin m)
    (price : limits S V A d) (input : Free S V B) (cuts : Index s → Finset ℝ) :
    let b := Q r X + (s+1)*(base s)^m * cutCount (members_finite h v).toFinset cuts
    ∃ (J : Finset Rod) (F : Finset ι), J.card ≤ 2*b ∧ F ⊆ V ∧ F.card ≤ 168*(d+2)*b ∧
      (∀ j ∉ J, protectedAt r X v j → ∃ i ∈ members X v, followsCuts A cuts i j.bar) ∧
      (∀ a ∈ V, a ∉ F → ∃ i ∈ members X v, followsCuts A cuts i (S a) ∧
        ∃ j < rows i, points (S a) ⊆ interior (span A (atRow i j))) := by
  intro cost
  obtain ⟨J,num,assigned⟩ := sum_strip_charges hs h v cuts 2
    (fun i j => assignedIn r i j → followsCuts A cuts i j.bar)
    (fun _ hi => assigned_one hs h hi cuts)
  obtain ⟨F,lim,free⟩ := sum_strip_charges hs h v cuts (168*(d+2))
    (fun i b => b ∈ V → Disjoint (points (S b)) (zone A i) ∨
      (followsCuts A cuts i (S b) ∧ ∃ j < rows i, points (S b) ⊆ interior (span A (atRow i j))))
    (fun _ hi => free_one hs h hi price cuts)
  refine ⟨J,F ∩ V,num,Finset.inter_subset_right,(Finset.card_le_card Finset.inter_subset_left).trans lim,?_,?_⟩
  · intro j out rep
    obtain ⟨i,hi,loc⟩ := assigned_index h rep
    exact ⟨i,hi,assigned j out i hi loc⟩
  intro a ha clear
  obtain ⟨p,hp⟩ := segment_nonempty (S a)
  have inside := input.inside a ha hp
  have mem : p ∈ boxSet B := ⟨Set.Ioo_subset_Icc_self inside.1,Set.Ioo_subset_Icc_self inside.2⟩
  rw [← (whole_partition h v).1] at mem
  obtain ⟨i,hi,hit⟩ := Set.mem_iUnion₂.mp mem
  exact ⟨i,hi,(free a (fun hx => clear (Finset.mem_inter.mpr ⟨hx,ha⟩)) i hi ha).resolve_left
    (fun dis => Set.disjoint_left.mp dis hp hit)⟩

end Lax610153Proofs
