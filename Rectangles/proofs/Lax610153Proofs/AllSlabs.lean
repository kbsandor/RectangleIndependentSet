import Lax610153Proofs.TrailRods
import Lax610153.Overlay

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.Predecessor
open Lax610153.Levels Lax610153.StripSchedule Lax610153.WholeStrips
open Lax610153.SweepCharges Lax610153.Slabs Lax610153.Overlay

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

/-- A segment surviving the fixed version and all stage-specific
exceptions lies strictly inside a slab of each selected scale. -/
theorem all_slabs {visits : List (Level S B m s × Sheet m s)} {D : List (Stage ι s)}
    {ds : List ℕ} {v : Fin m} {F : Finset Segment} {G : ℕ} {H : Memory}
    (parts : Partitions F v G H visits ds D) {e : Segment}
    (present : ∀ p ∈ visits, (∃ a ∈ p.1.q.free, S a = e) ∨
      (∃ j ∈ p.1.A.D \ p.1.A.M, j.bar = e))
    (clean : e ∉ Rod.bar '' everMissing visits v)
    (safe : ∀ w ∈ D, e ∉ Rod.bar '' (w.exceptions : Set Rod) ∧ e ∉ S '' (w.free : Set ι)) :
    ∀ w ∈ D, ∃ i ∈ w.strips, ∃ P ∈ w.slabs i, points e ⊆ interior P := by
  induction parts with
  | last => simp
  | @more H k l X Y d remaining cur tail rest here later ih =>
    intro w hw
    rcases List.mem_cons.mp hw with head | hw
    · subst w
      have hb : (k,X) ∈ ((k,X)::(l,Y)::tail) := List.mem_cons_self
      have avoid := safe cur List.mem_cons_self
      have location : inOneSlab X v cur.slabs e := by
        rcases present (k,X) hb with ⟨a,ha,eq⟩ | ⟨j,hj,eq⟩
        · have outside : a ∉ cur.free := fun mem => avoid.2 ⟨a,mem,eq⟩
          exact eq ▸ (here.losses.unassigned a ha outside).1
        · have outside : j ∉ cur.exceptions := fun mem => avoid.1 ⟨j,mem,eq⟩
          have never : j ∉ everMissing ((k,X)::(l,Y)::tail) v :=
            fun hit => clean ⟨j,hit,eq⟩
          exact eq ▸ here.losses.paired j outside (represented_at_clean_visit hb hj never)
      obtain ⟨⟨i,P⟩,⟨hi,hP,within⟩,_⟩ := location
      have strip : i ∈ (cur.strips : Set (Index s)) := here.index.symm ▸ hi
      exact ⟨i,strip,P,hP,within⟩
    · apply ih (fun p hp => present p (List.mem_cons_of_mem _ hp)) ?_
        (fun w hw => safe w (List.mem_cons_of_mem _ hw)) w hw
      rintro ⟨j,⟨p,hp,hj⟩,eq⟩
      exact clean ⟨j,⟨p,List.mem_cons_of_mem _ hp,hj⟩,eq⟩

variable {α : Type} [DecidableEq ι] [LinearOrder α]
variable {g : Rules ι} {policy : Policy S B m s α} {d total : ℕ}
variable {h k : Level S B m s} {X Y : Sheet m s} {ds : List ℕ}

private theorem advance_segment (advance : Advance g policy h d k) {e : Segment}
    (present : (∃ a ∈ h.q.free, S a = e) ∨ (∃ j ∈ h.A.D \ h.A.M, j.bar = e)) :
    (∃ a ∈ k.q.free, S a = e) ∨ (∃ j ∈ k.A.D \ k.A.M, j.bar = e) := by
  rcases present with ⟨a,ha,eq⟩ | ⟨j,hj,eq⟩
  · by_cases kept : a ∈ k.q.free
    · exact Or.inl ⟨a,kept,eq⟩
    · have member : e ∈ Rod.bar '' (k.A.D \ k.A.M) := by
        rw [advance.teeth]
        exact Or.inr ⟨a,⟨ha,kept⟩,eq⟩
      exact Or.inr member
  · exact Or.inr ⟨j,advance_assigned advance hj,eq⟩

theorem history_segment_from {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) {e : Segment}
    (present : (∃ a ∈ h.q.free, S a = e) ∨ (∃ j ∈ h.A.D \ h.A.M, j.bar = e)) :
    ∀ p ∈ visits, (∃ a ∈ p.1.q.free, S a = e) ∨ (∃ j ∈ p.1.A.D \ p.1.A.M, j.bar = e) := by
  induction hist with
  | nil =>
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact present
  | cons _ advance _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact present
    · exact ih (advance_segment advance present) p hp

/-- An input segment stays either free or assigned at every visit. -/
theorem history_segment {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) {a : ι} (input : a ∈ h.q.free) :
    ∀ p ∈ visits, (∃ b ∈ p.1.q.free, S b = S a) ∨
      (∃ j ∈ p.1.A.D \ p.1.A.M, j.bar = S a) :=
  history_segment_from hist (Or.inl ⟨a,input,rfl⟩)

/-- At the terminal visit, an input segment outside the common
exclusion stays free or is represented in the chosen version. -/
theorem history_terminal_segment {visits : List (Level S B m s × Sheet m s)}
    (hist : TrailHistory g policy h X ds k Y total visits) {a : ι} (input : a ∈ h.q.free)
    {v : Fin m} (clean : S a ∉ Rod.bar '' everMissing visits v) :
    (∃ b ∈ k.q.free, S b = S a) ∨
      (∃ j ∈ k.A.D \ k.A.M, j.bar = S a ∧ protectedAt k.book Y v j) := by
  have last := (history_endpoints hist).2
  rcases history_segment hist input (k,Y) last with free | ⟨j,hj,eq⟩
  · exact Or.inl free
  · exact Or.inr ⟨j,hj,eq,represented_at_clean_visit last hj (fun hm => clean ⟨j,hm,eq⟩)⟩

end Lax610153Proofs
