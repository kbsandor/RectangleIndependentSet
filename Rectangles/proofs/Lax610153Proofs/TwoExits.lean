import Lax610153.Fragments
import Lax610153Proofs.Partner
import Lax610153Proofs.SectorCard
import Lax610153Proofs.ExitBound
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Set.Finite.Lemmas

namespace Lax610153Proofs
open Lax610153.Extensions Lax610153.Atlas Lax610153.Groups
open Lax610153.Orders Lax610153.Sectors Lax610153.Mixed Lax610153.Fragments

private theorem exits_finite {L : Cell → Labels} {S : Set Cell} (f : S.Finite) :
    (exits S L).Finite :=
  (f.prod (Set.toFinite (Set.univ : Set Dir))).subset
    (fun z hz => ⟨hz.1.1, Set.mem_univ z.2⟩)

private theorem singleton_exits {L : Cell → Labels} {R : Cell} (two : mixed (L R) = 2) :
    (exits {R} L).ncard ≤ 2 := by
  obtain ⟨d, e, ne, corners, _⟩ := two_changes two
  have inc : exits {R} L ⊆ ({(R, d), (R, e)} : Set Incidence) := by
    rintro ⟨Q, a⟩ ha
    obtain rfl := Set.mem_singleton_iff.mp ha.1.1
    rcases (corners a).mp ha.1.2 with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have ne' : (R, d) ≠ (R, e) := fun eq => ne (congrArg Prod.snd eq)
  simpa only [Set.ncard_pair ne'] using
    Set.ncard_le_ncard inc ((Set.finite_singleton (R, e)).insert (R, d))

private theorem insert_exits_le {B R Q : Cell} {D M : Set Rod} {E : Set Stroke}
    {F : Finset Cell} {L : Cell → Labels} {S : Set Cell}
    (c : Plan B D M E F L) (sub : S ⊆ (F : Set Cell)) (hQ : Q ∈ S)
    (hR : R ∈ F) (out : R ∉ S) (two : mixed (L R) = 2) (j : Join L Q R) :
    (exits (insert R S) L).ncard ≤ (exits S L).ncard := by
  obtain ⟨ne, d, e, hd, he, eq⟩ := j
  obtain ⟨b, _, unique⟩ := two_dirs (L R) two he
  have old : (Q, d) ∈ exits S L := by
    refine ⟨⟨hQ, hd⟩, ?_⟩
    rintro ⟨T, hT, qT, a, qa⟩
    have same := unique_other c (sub hQ) hR (sub hT) hd ne qT eq qa
    exact out (same.symm ▸ hT)
  have inc : exits (insert R S) L ⊆
      ({(R, b)} : Set Incidence) ∪ (exits S L \ {(Q, d)}) := by
    rintro ⟨T, a⟩ ⟨⟨hT, ha⟩, noPartner⟩
    rcases Set.mem_insert_iff.mp hT with rfl | hTS
    · have ea : e ≠ a := by
        intro same
        subst a
        exact noPartner ⟨Q, Set.mem_insert_of_mem _ hQ, ne.symm, d, eq.symm⟩
      obtain rfl := unique a ⟨ha, ea⟩
      exact Or.inl (Set.mem_singleton _)
    · refine Or.inr ⟨⟨⟨hTS, ha⟩, ?_⟩, ?_⟩
      · rintro ⟨P, hP, tp, f, tf⟩
        exact noPartner ⟨P, Set.mem_insert_of_mem R hP, tp, f, tf⟩
      · intro removed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp removed)
        exact noPartner ⟨R, Set.mem_insert R S, ne, e, eq⟩
  have finite := exits_finite (L := L) (F.finite_toSet.subset sub)
  calc
    _ ≤ (({(R, b)} : Set Incidence) ∪ (exits S L \ {(Q, d)})).ncard :=
      Set.ncard_le_ncard inc ((Set.finite_singleton _).union finite.sdiff)
    _ ≤ ({(R, b)} : Set Incidence).ncard + (exits S L \ {(Q, d)}).ncard :=
      Set.ncard_union_le _ _
    _ = _ := by rw [Set.ncard_singleton, Nat.add_comm, Set.ncard_sdiff_singleton_add_one old finite]

theorem two_exits {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {C G : Set Cell} (c : Plan B D M E F L)
    (sub : G ⊆ (F : Set Cell)) (two : ∀ R ∈ G, mixed (L R) = 2)
    (hc : C ∈ chains G (Join L)) : (exits C L).ncard ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := hc
  let C := chain G (Join L) z
  have subF : C ⊆ (F : Set Cell) := fun _ h => sub h.1
  have finiteC := F.finite_toSet.subset subF
  let candidates : Set (Set Cell) := {S | S ⊆ C ∧ z ∈ S ∧ (exits S L).ncard ≤ 2}
  have finiteCandidates : candidates.Finite :=
    finiteC.powerset.subset (fun _ hs => hs.1)
  have start : candidates.Nonempty :=
    ⟨{z}, Set.singleton_subset_iff.mpr (chain_self hz),
      Set.mem_singleton z, singleton_exits (two z hz)⟩
  obtain ⟨S, hS, maximal⟩ := candidates.exists_max_image Set.ncard finiteCandidates start
  have closed {Q R : Cell} (hQ : Q ∈ S) (hR : R ∈ C) (j : Join L Q R) : R ∈ S := by
    by_contra out
    have bound := insert_exits_le c (hS.1.trans subF) hQ (subF hR) out (two R hR.1) j
    have larger : insert R S ∈ candidates :=
      ⟨Set.insert_subset hR hS.1, Set.mem_insert_of_mem R hS.2.1, bound.trans hS.2.2⟩
    have grows := maximal _ larger
    rw [Set.ncard_insert_of_notMem out (finiteC.subset hS.1)] at grows
    exact Nat.not_succ_le_self _ grows
  have covers : C ⊆ S := by
    intro R hR
    have path := hR.2
    clear hR
    induction path with
    | refl => exact hS.2.1
    | tail path step ih => exact closed ih ⟨step.2.1, path.tail step⟩ step.2.2
  have allTiles := Set.Subset.antisymm hS.1 covers
  change (exits C L).ncard ≤ 2
  exact allTiles ▸ hS.2.2

end Lax610153Proofs
