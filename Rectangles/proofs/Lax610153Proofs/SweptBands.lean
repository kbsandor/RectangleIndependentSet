import Lax610153Proofs.BandBounds
import Lax610153Proofs.SliceCover
import Lax610153Proofs.SliceComplexity

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Definitions Lax610153.Regions Lax610153.TimeRanges
open Lax610153.Bands Lax610153.Predecessor Lax610153.StripPrefixes Lax610153.BandRegions
open Lax610153.StripFamily Lax610153.CyclicStrip Lax610153.PrefixOrder Lax610153.StripSchedule
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ} {r : Record A m s}
variable {f g : Tick → Prop} {X : Sheet m s}

theorem sweep_mono (A : Source B) (h : ∀ x, f x → g x) : sweep A f ⊆ sweep A g := by
  rintro p ⟨C,hC,a,b,ab,read,mem⟩
  refine ⟨C,hC,a,b,ab,?_,mem⟩
  intro t ht
  obtain ⟨d,hd⟩ := read t ht
  exact ⟨d,h _ hd⟩

/-- A finite time representation gives the exact swept region by
taking the closed span of each band. A puncture or two meeting
intervals need no special endpoint convention. -/
theorem sweep_eq (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    {W : Set (Set Tick)} (fin : W.Finite) (bands : ∀ I ∈ W, Band I)
    (exactly : ∀ a, f a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1) :
    (∀ I ∈ W, panel I ∈ A.U ∧ lower I ≤ upper I) ∧
      sweep A f = ⋃ I ∈ W, ((A.m (panel I)).part (lower I) (upper I)).region := by
  have sub (I : Set Tick) (hI : I ∈ W) : I ⊆ states r :=
    fun x hx => state _ ((exactly x).mpr ⟨I,hI,x,hx,rfl⟩)
  have bounds (I : Set Tick) (hi : I ∈ W) := band_bounds r (bands I hi) (sub I hi)
  refine ⟨fun I hi => ⟨(bounds I hi).1,(bounds I hi).2.1⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro p ⟨C,hC,a,b,ab,read,mem⟩
    let F := {I ∈ W | panel I = C}
    have cov : ∀ t ∈ Set.Ioo a b, ∃ I ∈ F, t ∈ Set.Icc (lower I) (upper I) := by
      intro t ht
      obtain ⟨d,hd⟩ := read t ht
      obtain ⟨I,hi,x,hx,eq⟩ := (exactly _).mp hd
      obtain ⟨host,range⟩ := (bounds I hi).2.2.1 x hx
      have eqt : time x = t := congrArg Prod.snd eq
      exact ⟨I,⟨hi,host.symm.trans (congrArg Prod.fst eq)⟩,eqt ▸ range⟩
    have hp := part_covered (A.valid _ hC) F (fin.subset (fun _ h => h.1)) lower upper ab cov mem
    obtain ⟨I,hI,pt⟩ := Set.mem_iUnion₂.mp hp
    refine Set.mem_iUnion₂.mpr ⟨I,hI.1,?_⟩
    rw [hI.2]
    exact pt
  · intro p hp
    obtain ⟨I,hI,pt⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hc,le,each,inner⟩ := bounds I hI
    refine ⟨panel I,hc,lower I,upper I,le,?_,pt⟩
    intro t ht
    obtain ⟨x,hx,eq⟩ := inner ht
    exact ⟨x.2,(exactly _).mpr ⟨I,hI,x,hx,Prod.ext (each x hx).1 eq⟩⟩

theorem sweep_complexity (r : Record A m s) (state : ∀ x, f x → x ∈ states r)
    (rows : intervals f n) :
    IsRegion (sweep A f) ∧ sides (sweep A f) ≤ 32*n^2 := by
  obtain ⟨W,fin,size,bands,eq⟩ := rows
  obtain ⟨valid,identity⟩ := sweep_eq r state fin bands eq
  rw [identity]
  obtain ⟨region,price⟩ := slice_complexity A W fin panel lower upper valid
  exact ⟨region,price.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2))⟩

end Lax610153Proofs
