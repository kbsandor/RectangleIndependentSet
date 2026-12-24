import Lax610153.SweepCharges
import Lax610153Proofs.WholeRows
import Lax610153Proofs.PanelContacts
import Lax610153Proofs.PartFrontier
import Lax610153Proofs.LineCover
import Lax610153Proofs.InitialContacts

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

open Lax610153.Spines Lax610153.Arms Lax610153.Extensions Lax610153.Required Lax610153.Sweeps
open Lax610153.Panels Lax610153.Combs Lax610153.Provisional
variable {j : Rod} {C D : Set Cell} {w u : Stroke} {a b : Tick}
open Lax610153.SweepCharges
variable {ι : Type} {S : ι → Segment} {V : Finset ι} {d : ℕ}

theorem segment_connected (e : Segment) : IsPreconnected (points e) := by
  simpa only [Set.inter_self] using contact_connected e e

theorem segment_nonempty (e : Segment) : (points e).Nonempty :=
  ⟨_,along_mem.mpr ⟨le_rfl,e.length_pos.le⟩⟩

theorem segment_strict {e : Segment} {P : Region} (closed : IsClosed P)
    (clear : Disjoint (points e) (frontier P)) : respects e P := by
  have sub : points e ⊆ interior P ∪ Pᶜ := by
    intro p hp
    by_cases h : p ∈ P
    · exact Or.inl (by
        by_contra out
        exact Set.disjoint_left.mp clear hp ⟨subset_closure h,out⟩)
    exact Or.inr h
  have sep : Disjoint (interior P) Pᶜ := Set.disjoint_left.mpr (fun _ hp out => out (interior_subset hp))
  rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep sub
      (segment_connected e) with inside | outside
  · exact Or.inl inside
  · exact Or.inr (Set.disjoint_left.mpr fun _ p q => outside p q)

/-- Take a single union of exceptions, so a segment with multiple
contacts is charged once. -/
theorem collect_charges {α β : Type} (W : Finset α) (cost : α → ℕ) (safe : α → β → Prop)
    (each : ∀ a ∈ W, ∃ J : Finset β, J.card ≤ cost a ∧ ∀ b ∉ J, safe a b) :
    ∃ J : Finset β, J.card ≤ ∑ a ∈ W, cost a ∧ ∀ b ∉ J, ∀ a ∈ W, safe a b := by
  classical
  have all (a : α) : ∃ J : Finset β, J.card ≤ cost a ∧ ∀ b ∉ J, a ∈ W → safe a b := by
    by_cases ha : a ∈ W
    · obtain ⟨J,c,h⟩ := each _ ha
      exact ⟨J,c,fun b hb _ => h b hb⟩
    · exact ⟨∅,by simp,fun _ _ h => (ha h).elim⟩
  choose bad count good using all
  refine ⟨W.biUnion bad,Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => count a),?_⟩
  intro b hb a ha
  exact good a b (fun h => hb (Finset.mem_biUnion.mpr ⟨a,ha,h⟩)) ha

theorem collect_fixed {α β : Type} (W : Finset α) (cost : ℕ) (safe : α → β → Prop)
    (each : ∀ a ∈ W, ∃ J : Finset β, J.card ≤ cost ∧ ∀ b ∉ J, safe a b) :
    ∃ J : Finset β, J.card ≤ W.card * cost ∧ ∀ b ∉ J, ∀ a ∈ W, safe a b := by
  simpa only [Finset.sum_const,smul_eq_mul] using collect_charges W (fun _ => cost) safe each

private theorem span_contacts (price : limits S V A d) (I : Set Tick)
    (hc : panel I ∈ A.U) (le : lower I ≤ upper I) :
    ∃ J : Finset ι, J.card ≤ 168*(d+2) ∧ ∀ b ∉ J, b ∈ V →
      respects (S b) (span A I) ∧
      Disjoint (points (S b)) ((A.m (panel I)).cutAt (lower I)) ∧
      Disjoint (points (S b)) ((A.m (panel I)).cutAt (upper I)) := by
  obtain ⟨F,_,nf,hf⟩ := panel_contacts hc (price.1 _ hc)
  obtain ⟨L,_,nl,hl⟩ := cut_contacts (price.2 _ hc (lower I))
  obtain ⟨U,_,nu,hu⟩ := cut_contacts (price.2 _ hc (upper I))
  refine ⟨F ∪ (L ∪ U),?_,?_⟩
  · have le₁ := Finset.card_union_le F (L ∪ U)
    have le₂ := Finset.card_union_le L U
    omega
  intro b away hb
  have Lout : Disjoint (points (S b)) ((A.m (panel I)).cutAt (lower I)) :=
    Set.disjoint_left.mpr fun p hp hit =>
      away (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (hl b hb ⟨p,hp,hit⟩)))))
  have Uout : Disjoint (points (S b)) ((A.m (panel I)).cutAt (upper I)) :=
    Set.disjoint_left.mpr fun p hp hit =>
      away (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (hu b hb ⟨p,hp,hit⟩)))))
  refine ⟨segment_strict (motion_region_closed (part_valid (A.valid _ hc) le).1) ?_,Lout,Uout⟩
  apply Set.disjoint_left.mpr
  intro p hp contact
  have loc := part_frontier (A.valid _ hc) le contact
  rw [A.region _ hc] at loc
  rcases loc with side | lo | up
  · exact away (Finset.mem_union.mpr (.inl (hf b hb ⟨p,hp,side⟩)))
  · exact Set.disjoint_left.mp Lout hp lo
  · exact Set.disjoint_left.mp Uout hp up

/-- Keep every interval-end contact, including a cut hidden by a union. -/
theorem free_bands (r : Record A m s) (price : limits S V A d)
    (state : ∀ x, f x → x ∈ states r)
    {W : Set (Set Tick)} (fin : W.Finite) (bands : ∀ I ∈ W, Band I)
    (eq : ∀ a, f a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1) :
    ∃ J : Finset ι, J.card ≤ 168*(d+2)*W.ncard ∧ ∀ b ∉ J, b ∈ V →
      (Disjoint (points (S b)) (sweep A f) ∨
        ∃ I ∈ W, points (S b) ⊆ interior (span A I) ∧ span A I ⊆ sweep A f) ∧
      ∀ I ∈ W, Disjoint (points (S b)) ((A.m (panel I)).cutAt (lower I)) ∧
        Disjoint (points (S b)) ((A.m (panel I)).cutAt (upper I)) := by
  obtain ⟨valid,identity⟩ := sweep_eq r state fin bands eq
  let safe (I : Set Tick) (b : ι) := b ∈ V →
      respects (S b) (span A I) ∧
      Disjoint (points (S b)) ((A.m (panel I)).cutAt (lower I)) ∧
      Disjoint (points (S b)) ((A.m (panel I)).cutAt (upper I))
  have each (I : Set Tick) (hi : I ∈ fin.toFinset) :=
    span_contacts price I (valid I (fin.mem_toFinset.mp hi)).1 (valid I (fin.mem_toFinset.mp hi)).2
  obtain ⟨J,size,good⟩ := collect_fixed fin.toFinset (168*(d+2)) safe each
  refine ⟨J,by rw [Set.ncard_eq_toFinset_card _ fin, Nat.mul_comm]; exact size,?_⟩
  intro b away hb
  have out (I : Set Tick) (hi : I ∈ W) := good b away I (fin.mem_toFinset.mpr hi) hb
  refine ⟨?_,fun I hi => (out I hi).2⟩
  by_cases h : Disjoint (points (S b)) (sweep A f)
  · exact Or.inl h
  obtain ⟨p,hp,loc⟩ := Set.not_disjoint_iff.mp h
  rw [identity] at loc
  obtain ⟨I,hi,hit⟩ := Set.mem_iUnion₂.mp loc
  rcases (out I hi).1 with yes | no
  · refine Or.inr ⟨I,hi,yes,?_⟩
    rw [identity]
    exact fun _ ha => Set.mem_iUnion₂.mpr ⟨I,hi,ha⟩
  · exact (Set.disjoint_left.mp no hp hit).elim

theorem free_sides (r : Record A m s) (price : limits S V A d)
    (state : ∀ x, f x → x ∈ states r) (rep : intervals f n) :
    ∃ J : Finset ι, J.card ≤ 168*(d+2)*n ∧ ∀ b ∉ J, b ∈ V → respects (S b) (sweep A f) := by
  obtain ⟨W,fin,count,bands,eq⟩ := rep
  obtain ⟨J,size,out⟩ := free_bands r price state fin bands eq
  refine ⟨J,size.trans (Nat.mul_le_mul_left _ count),?_⟩
  intro b away hb
  rcases (out b away hb).1 with no | ⟨_,_,yes,sub⟩
  · exact Or.inr no
  · exact Or.inl (yes.trans (interior_mono sub))

end Lax610153Proofs
