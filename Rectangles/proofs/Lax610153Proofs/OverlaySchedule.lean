import Lax610153Proofs.OverlayStep
import Lax610153Proofs.TrailRods
import Lax610153Proofs.InitialContacts
import Lax610153Proofs.MixedSchedule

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

theorem history_head (hist : TrailHistory g policy k X ds l Y total visits) :
    ∃ tail, visits = (k,X)::tail := by
  cases hist <;> exact ⟨_,rfl⟩

theorem overlay_history (hs : 0 < s) (hG : 0 < G) (F : Finset Segment) (v : Fin m)
    (hist : TrailHistory g policy k X ds l Y total visits)
    (positive : ∀ u ∈ ds, 0 < u) (price : limits S k.q.free k.A d)
    (good : ∀ P ∈ H.earlier, IsRegion P) :
    ∃ stages, Partitions F v G H visits (d::ds) stages := by
  induction hist generalizing H d with
  | nil => exact ⟨[],.last price⟩
  | @cons a b t U V W e n es tail present adv _ rest ih =>
    have later := history_present rest (b,V) (history_endpoints rest).1
    obtain ⟨D,here⟩ := overlay_step hs hG present later price v F H good
    have fees : limits S b.q.free b.A e := advance_contacts adv (positive e List.mem_cons_self)
    obtain ⟨stages,next⟩ := ih (fun _ hx => positive _ (List.mem_cons_of_mem e hx)) fees
      (stage_regions here good)
    obtain ⟨visits',eq⟩ := history_head rest
    subst tail
    exact ⟨D::stages,.more here next⟩

omit [DecidableEq ι] in
theorem partitions_length {F : Finset Segment} {stages : List (Stage ι s)}
    (p : Partitions F v G H visits ds stages) :
    stages.length + 1 = visits.length ∧ ds.length = visits.length := by
  induction p with
  | last => exact ⟨rfl,rfl⟩
  | more _ _ ih =>
    simp only [List.length_cons] at *
    omega

/-- Whole-frame stages for every nonterminal visit, from the empty frame
to the final stopped level. The same version is used in the cumulative
loss bound, the mark choices, all the partitions and the terminal visit. -/
theorem overlay_schedule {V : Finset ι} (size : proper B) (input : Free S V B)
    (hm : 0 < m) (hs : 2 ≤ s) (large : 1024 ≤ m) (square : s = m^2)
    (hG : 0 < G) (g : Rules ι)
    (d : ℕ) (pd : 0 < d) (stop : Stopped S B g d ⟨V,∅⟩)
    (ds : List ℕ) (hd : ∀ e ∈ ds, 0 < e) :
    ∃ (first last : Level S B m s) (X Y : Sheet m s) (total : ℕ)
      (visits : List (Level S B m s × Sheet m s)) (v : Fin m) (stages : List (Stage ι s)),
      first.q = ⟨V,∅⟩ ∧ Initial first.A first.book ∧ Q first.book X = 1+m ∧
      (∀ u, (X.layers u).rings = ∅ ∧ (locations (X.paths u)).ncard = 1) ∧
      TrailHistory g MateRound.neutralPolicy first X ds last Y total visits ∧
      (everMissing visits v).Finite ∧
      (s*m) * (everMissing visits v).ncard ≤
        (4*s) * (V.card - last.q.free.card) + (s*m*64) * total ∧
      Partitions (V.image S) v G emptyMemory visits (d::ds) stages ∧ stages.length = ds.length := by
  obtain ⟨first,last,X,Y,total,start,init,rows,single,trail,_⟩ :=
    mixed_schedule size input hm hs large square g ds hd
  obtain ⟨visits,v,hist,fin,cost⟩ := trail_ever_best hm init trail
  rw [start] at cost
  have stopped : Stopped S B g d first.q := start.symm ▸ stop
  have price : limits S first.q.free first.A d := initial_contacts init first.recorded pd stopped
  obtain ⟨stages,parts⟩ := overlay_history (by omega : 0 < s) hG (V.image S) v hist hd price
    (H := emptyMemory) (by simp [emptyMemory])
  obtain ⟨a,b⟩ := partitions_length parts
  rw [List.length_cons] at b
  exact ⟨first,last,X,Y,total,visits,v,stages,start,init,rows,single,hist,fin,cost,parts,
    Nat.succ.inj (a.trans b.symm)⟩

end Lax610153Proofs
