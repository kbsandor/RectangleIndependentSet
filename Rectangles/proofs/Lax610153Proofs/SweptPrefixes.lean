import Lax610153Proofs.SweptBands
import Lax610153Proofs.SweptArm
import Lax610153Proofs.AssignedEvents

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Definitions Lax610153.Regions Lax610153.TimeRanges
open Lax610153.Bands Lax610153.Predecessor Lax610153.StripPrefixes Lax610153.BandRegions
open Lax610153.StripFamily Lax610153.CyclicStrip Lax610153.PrefixOrder Lax610153.StripSchedule
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s}
variable {f g : Tick → Prop} {X : Sheet m s}
open Lax610153.Arms Lax610153.Extensions

theorem prefix_bound (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    (rows : intervals f n) :
    IsRegion (sweep A f) ∧ sides (sweep A f) ≤ 32*n^2 ∧
    ∃ ends : Set (Set Cell × ℝ), ends.Finite ∧ ends.ncard ≤ 2*n ∧
    ∀ C ∈ A.U, ∀ (w : Stroke) (x : ℝ), x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi →
      (A.m C).fits w x → (C,(A.m C).time w) ∉ ends →
      (∃ d, f ((C,(A.m C).time w),d)) → arm w.tip x ⊆ interior (sweep A f) := by
  obtain ⟨region,cost⟩ := sweep_complexity r state rows
  obtain ⟨W,fin,size,bands,eq⟩ := rows
  let left (I : Set Tick) := (panel I,lower I)
  let right (I : Set Tick) := (panel I,upper I)
  refine ⟨region,cost,left '' W ∪ right '' W,(fin.image _).union (fin.image _),?_,?_⟩
  · rw [two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add ((Set.ncard_image_le fin).trans size) ((Set.ncard_image_le fin).trans size))
  · rintro C hc w x hx fit away ⟨d,entry⟩
    obtain ⟨I,hI,y,hy,e⟩ := (eq _).mp entry
    have sub : I ⊆ states r := fun a ha => state a ((eq a).mpr ⟨I,hI,a,ha,rfl⟩)
    obtain ⟨_,_,each,inner⟩ := band_bounds r (bands _ hI) sub
    have host : panel I = C := (each y hy).1.symm.trans (congrArg Prod.fst e)
    have timeEq : time y = (A.m C).time w := congrArg Prod.snd e
    have t := (each y hy).2
    rw [timeEq] at t
    have entered : (A.m C).time w ∈ Set.Ioo (lower I) (upper I) :=
      ⟨lt_of_le_of_ne t.1 (fun h => away (Or.inl ⟨I,hI,Prod.ext host h⟩)),
       lt_of_le_of_ne t.2 (fun h => away (Or.inr ⟨I,hI,Prod.ext host h.symm⟩))⟩
    apply swept_arm A f hc hx fit entered
    intro t ht
    obtain ⟨u,hu,eqt⟩ := inner ht
    exact ⟨u.2,(eq _).mpr ⟨I,hI,u,hu,Prod.ext ((each u hu).1.trans host) eqt⟩⟩

/-- The swept prefixes are nested regions in the original frame
coordinates, with at most 32 ((s+1)K)^2 corner incidences each. -/
theorem prefix_geometry (hs : 0 < s) (present : presents r X) (v : Fin m)
    (g : ℝ → Tick → Prop)
    (strip : (∃ u ∈ X.paths v, g = pathReading u) ∨
      ∃ C ∈ (X.layers v).rings, g = reading C) :
    let k := (s+1)*(base s)^m
    (∀ z t, sweep A (g z) ⊆ sweep A (g t) ∨ sweep A (g t) ⊆ sweep A (g z)) ∧
    ∀ z, IsRegion (sweep A (g z)) ∧ sides (sweep A (g z)) ≤ 32*k^2 ∧
      ∃ ends : Set (Set Cell × ℝ), ends.Finite ∧ ends.ncard ≤ 2*k ∧
      ∀ C ∈ A.U, ∀ (w : Stroke) (x : ℝ), x ∈ Set.Ioo w.tip.rod.bar.lo w.tip.rod.bar.hi →
        (A.m C).fits w x → (C,(A.m C).time w) ∉ ends →
        (∃ d, g z ((C,(A.m C).time w),d)) → arm w.tip x ⊆ interior (sweep A (g z)) := by
  intro k
  have counts := strip_prefixes hs present v
  have aux : (∀ z t, (∀ a, g z a → g t a) ∨ (∀ a, g t a → g z a)) ∧
      ∀ z, (∀ a, g z a → a ∈ states r) ∧ intervals (g z) k := by
    rcases strip with ⟨u,h,rfl⟩ | ⟨C,h,rfl⟩
    · refine ⟨path_nested u, fun z => ⟨?_,?_⟩⟩
      · rintro a ⟨x,hx,_,i,hi,ex⟩
        have st := ((present.2 v).inside u h i hi ⟨x,hx,rfl⟩).1
        change a.1.1 ∈ A.U ∧ a.1.2 ∈ Set.Icc (r.R.lo a.1.1) (r.R.hi a.1.1)
        rw [← ex]
        exact st
      · obtain ⟨W,fin,le,rest⟩ := (counts.1 u h).2 z
        exact ⟨W,fin,le.trans ((counts.1 u h).1.trans (Nat.le_mul_of_pos_left _ (by omega))),rest⟩
    · have rings := (present.1.1 v).cycles
      refine ⟨reading_nested (rings.regular _ h), fun z => ⟨?_,?_⟩⟩
      · rintro a ⟨x,hx,i,hi,ex⟩
        have st := rings.inside _ h i hi x hx.1
        change a.1.1 ∈ A.U ∧ a.1.2 ∈ Set.Icc (r.R.lo a.1.1) (r.R.hi a.1.1)
        rw [← ex]
        exact st
      · obtain ⟨W,fin,le,rest⟩ := (counts.2 C h).2 z
        exact ⟨W,fin,le.trans (Nat.mul_le_mul_left _ (counts.2 C h).1),rest⟩
  exact ⟨fun z t => (aux.1 z t).imp (sweep_mono A) (sweep_mono A),
    fun z => prefix_bound r (aux.2 z).1 (aux.2 z).2⟩

end Lax610153Proofs
