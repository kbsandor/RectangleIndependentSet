import Lax610153Proofs.StripLosses

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Regions
open Lax610153.Spines Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.TimeRanges Lax610153.Versions Lax610153.StripPrefixes
open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s}
variable {v : Fin m} {i : Index s}

private theorem together_in_prefix (h : presents r X) (hi : i ∈ members X v)
    {a b : Tick} (event : oneEvent X v a b) (t : ℝ) :
    readAt i t a ↔ readAt i t b := by
  have shared : ∃ j ∈ members X v, togetherAt (readAt j) a b := by
    rcases event with ⟨u,hu,read⟩ | ⟨c,hc,read⟩
    · exact ⟨.inl u,Or.inl ⟨u,hu,rfl⟩,read⟩
    · exact ⟨.inr c,Or.inr ⟨c,hc,rfl⟩,read⟩
  obtain ⟨j,hj,⟨z,entered⟩,sync⟩ := shared
  by_cases same : i = j
  · subst j
    exact sync t
  have absent {x : Tick} (hx : readAt j z x) : ¬ readAt i t x := by
    intro inOther
    have state := prefix_state h hj z x hx
    have thisWhole := (whole_read h hj x).mpr ⟨z,hx⟩
    have otherWhole := (whole_read h hi x).mpr ⟨t,inOther⟩
    exact same ((whole_unique h v x state).unique ⟨hi,otherWhole⟩ ⟨hj,thisWhole⟩)
  exact iff_of_false (absent entered) (absent ((sync z).mp entered))

/-- Only band endpoints can charge a represented tooth at a terminal
prefix. The two tooth events agree even when their strip is different
from the one whose prefix is currently cut. -/
theorem terminal_assigned (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v)
    (t : ℝ) :
    ∃ J : Finset Rod, J.card ≤ 2*((s+1)*(base s)^m) ∧
      ∀ j ∉ J, protectedAt r X v j → respects j.bar (portion A i t) := by
  classical
  obtain ⟨J,count,record⟩ := assigned_sides r (prefix_state h hi t) ((strip_intervals hs h hi).2 t)
  refine ⟨J,count,?_⟩
  intro j hj rep
  obtain ⟨k,hk,_,C,hC,D,hD,w,hw,u,hu,tw,tu,event⟩ := assigned_event h v rep
  have sync := together_in_prefix h hi event t
  have sides := record j hj k hk C hC D hD w hw u hu tw tu sync
  exact (em (readAt i t (eventCopy A r.R C k w))).imp sides.1 sides.2

/-- Charge free and represented terminal segments together by their
physical segment. A segment outside this finite exceptional family
lies strictly on one side of the chosen prefix. -/
theorem terminal_prefix_losses {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ}
    (hs : 0 < s) (h : presents r X) (hi : i ∈ members X v) (price : limits S V A d) (t : ℝ) :
    ∃ E : Finset Segment, E.card ≤ (2+168*(d+2))*((s+1)*(base s)^m) ∧
      ∀ e ∉ E, ((∃ a ∈ V, S a = e) ∨ (∃ j, protectedAt r X v j ∧ j.bar = e)) →
        respects e (portion A i t) := by
  classical
  obtain ⟨J,jCount,assigned⟩ := terminal_assigned hs h hi t
  obtain ⟨F,fCount,free⟩ := free_sides r price (prefix_state h hi t) ((strip_intervals hs h hi).2 t)
  let E := J.image Rod.bar ∪ F.image S
  have size : E.card ≤ (2+168*(d+2))*((s+1)*(base s)^m) := by
    rw [Nat.add_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_image_le).trans jCount) ((Finset.card_image_le).trans fCount))
  refine ⟨E,size,?_⟩
  rintro e clean (⟨a,ha,eq⟩ | ⟨j,hj,eq⟩)
  · have out : a ∉ F := fun hit =>
      clean (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,hit,eq⟩))
    exact eq ▸ free a out ha
  · have out : j ∉ J := fun hit =>
      clean (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,hit,eq⟩))
    exact eq ▸ assigned j out hj

end Lax610153Proofs
