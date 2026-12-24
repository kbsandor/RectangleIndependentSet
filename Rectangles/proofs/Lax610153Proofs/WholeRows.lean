import Lax610153.WholeStrips
import Lax610153Proofs.PairedSlices
import Lax610153Proofs.RenderSize
import Lax610153Proofs.ClockBand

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

theorem whole_path (u : Strip) (a : Tick) :
    whole (s := s) (.inl u) a ↔ ∃ j ≤ u.len, lies u j a := by
  constructor
  · rintro ⟨j,hj,_,⟨x,hx,rfl⟩,e⟩
    exact ⟨j,Nat.le_of_lt_succ hj,x,hx,e⟩
  · rintro ⟨j,hj,x,hx,e⟩
    exact ⟨j,Nat.lt_succ_of_le hj,u.route x j,⟨x,hx,rfl⟩,e⟩

theorem whole_cycle (c : Cycle s) (a : Tick) :
    whole (.inr c) a ↔ occupies c c.base a := by
  constructor
  · rintro ⟨j,hj,_,⟨x,hx,rfl⟩,e⟩
    exact ⟨x,hx,j,hj,e⟩
  · rintro ⟨x,hx,j,hj,e⟩
    exact ⟨j,hj,c.row j x,⟨x,hx,rfl⟩,e⟩

theorem members_finite (h : presents r X) (v : Fin m) : (members X v).Finite :=
  ((h.2 v).finite.image _).union ((h.1.1 v).cycles.finite.image _)

theorem row_data (h : presents r X) (hi : i ∈ members X v) :
    0 < rows i ∧ ∀ j < rows i, Band (atRow i j) ∧ atRow i j ⊆ states r := by
  rcases hi with ⟨u,hu,rfl⟩ | ⟨c,hc,rfl⟩
  · refine ⟨Nat.succ_pos _,fun j hj => ?_⟩
    have le := Nat.le_of_lt_succ (show j < u.len + 1 from hj)
    exact ⟨((h.2 v).valid _ hu).interval j le,fun _ hy => ((h.2 v).inside _ hu _ le hy).1⟩
  · have reg := (h.1.1 v).cycles.regular _ hc
    refine ⟨reg.positive,fun j hj => ?_⟩
    have map := reg.maps j hj
    obtain ⟨t,law,read⟩ := map.read
    refine ⟨band_image reg.band map.fixed law read,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (h.1.1 v).cycles.inside _ hc j hj x hx

theorem whole_state (h : presents r X) (hi : i ∈ members X v) :
    ∀ a, whole i a → a ∈ states r := by
  rintro a ⟨j,hj,b,hb,eq⟩
  have mem := (row_data h hi).2 j hj |>.2 hb
  change a.1.1 ∈ A.U ∧ a.1.2 ∈ Set.Icc (r.R.lo a.1.1) (r.R.hi a.1.1)
  rw [← eq]
  exact mem

theorem whole_intervals (h : presents r X) (hi : i ∈ members X v) :
    intervals (whole i) (rows i) := by
  let J := (Finset.range (rows i) : Set ℕ)
  have fin : J.Finite := Finset.finite_toSet _
  refine ⟨atRow i '' J,fin.image _,?_,?_,?_⟩
  · exact (Set.ncard_image_le fin).trans (by unfold J; rw [Set.ncard_coe_finset, Finset.card_range])
  · rintro _ ⟨j,hj,rfl⟩
    exact ((row_data h hi).2 j (Finset.mem_range.mp hj)).1
  intro a
  constructor
  · rintro ⟨j,hj,y,hy,eq⟩
    exact ⟨_,⟨j,Finset.mem_range.mpr hj,rfl⟩,y,hy,eq⟩
  · rintro ⟨_,⟨j,hj,rfl⟩,y,hy,eq⟩
    exact ⟨j,Finset.mem_range.mp hj,y,hy,eq⟩

private theorem path_position (h : presents r X) {u : Strip} (hu : u ∈ X.paths v)
    {a : Tick} (ha : whole (s := s) (.inl u) a) : ¬ onRing (X.layers v).rings a := by
  obtain ⟨j,hj,x,hx,eq⟩ := (whole_path _ _).mp ha
  have mem := (h.2 v).inside u hu j hj ⟨x,hx,rfl⟩
  rintro ⟨c,hc,y,hy,k,hk,e⟩
  exact mem.2 ⟨c,hc,y,hy,k,hk,e.trans eq.symm⟩

/-- Every state belongs to one strip regardless of the outgoing copy. -/
theorem whole_unique (h : presents r X) (v : Fin m) (a : Tick) (ha : a ∈ states r) :
    ∃! i, i ∈ members X v ∧ whole i a := by
  by_cases cyc : onRing (X.layers v).rings a
  · obtain ⟨c,hc,occ⟩ := cyc
    refine ⟨.inr c,⟨Or.inr ⟨_,hc,rfl⟩,(whole_cycle _ _).mpr occ⟩,?_⟩
    rintro i ⟨⟨u,hu,rfl⟩ | ⟨d,hd,rfl⟩,hi⟩
    · exact (path_position h hu hi ⟨c,hc,occ⟩).elim
    · exact congrArg Sum.inr ((h.1.1 v).cycles.apart d hd c hc a ((whole_cycle _ _).mp hi) occ)
  obtain ⟨⟨u,j⟩,⟨⟨hu,hj⟩,pos⟩,unique⟩ := (h.2 v).rows a ⟨ha,cyc⟩
  refine ⟨.inl u,⟨Or.inl ⟨_,hu,rfl⟩,(whole_path _ _).mpr ⟨j,hj,pos⟩⟩,?_⟩
  rintro i ⟨⟨p,hp,rfl⟩ | ⟨d,hd,rfl⟩,hi⟩
  · obtain ⟨k,hk,atPos⟩ := (whole_path _ _).mp hi
    exact congrArg Sum.inl (congrArg Prod.fst (unique (p,k) ⟨⟨hp,hk⟩,atPos⟩))
  · exact (cyc ⟨d,hd,(whole_cycle _ _).mp hi⟩).elim

theorem whole_read (h : presents r X) (hi : i ∈ members X v) (a : Tick) :
    whole i a ↔ ∃ t, readAt i t a := by
  rcases hi with ⟨u,hu,rfl⟩ | ⟨c,hc,rfl⟩
  · rw [whole_path]
    constructor
    · rintro ⟨j,hj,x,hx,e⟩
      exact ⟨time x,x,hx,le_rfl,j,hj,e⟩
    · rintro ⟨z,x,hx,_,j,hj,e⟩
      exact ⟨j,hj,x,hx,e⟩
  · rw [whole_cycle]
    constructor
    · rintro ⟨x,hx,j,hj,e⟩
      exact ⟨time x,x,⟨hx,upto_refl ((h.1.1 v).cycles.regular _ hc) _⟩,j,hj,e⟩
    · rintro ⟨z,x,hx,j,hj,e⟩
      exact ⟨x,hx.1,j,hj,e⟩

theorem strip_intervals (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v) :
    rows i ≤ (base s)^m ∧ ∀ z, intervals (readAt i z) ((s+1)*(base s)^m) := by
  have bounds := strip_prefixes hs h v
  rcases hi with ⟨u,hu,rfl⟩ | ⟨c,hc,rfl⟩
  · have ⟨size,pref⟩ := bounds.1 _ hu
    refine ⟨size,fun z => ?_⟩
    obtain ⟨W,fin,le,rest⟩ := pref z
    exact ⟨W,fin,le.trans (size.trans (Nat.le_mul_of_pos_left _ (by omega))),rest⟩
  · have ⟨size,pref⟩ := bounds.2 _ hc
    refine ⟨size,fun z => ?_⟩
    obtain ⟨W,fin,le,rest⟩ := pref z
    exact ⟨W,fin,le.trans (Nat.mul_le_mul_left _ size),rest⟩

theorem prefix_state (h : presents r X) (hi : i ∈ members X v) (t : ℝ) :
    ∀ a, readAt i t a → a ∈ states r :=
  fun a ha => whole_state h hi a ((whole_read h hi a).mpr ⟨t,ha⟩)

theorem portion_subset (h : presents r X) (hi : i ∈ members X v) (t : ℝ) :
    portion A i t ⊆ zone A i :=
  sweep_mono _ (fun a ha => (whole_read h hi a).mpr ⟨t,ha⟩)

end Lax610153Proofs
