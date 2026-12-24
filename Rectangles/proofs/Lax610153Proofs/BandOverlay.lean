import Lax610153.Bands

/-!
# Linear size overlay of disjoint bands
-/

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.Orientation

private theorem unused_band_coordinate (A B : Finset (Set Tick))
    (ha : ∀ I ∈ A, Band I) (hb : ∀ J ∈ B, Band J)
    (da : (A : Set (Set Tick)).PairwiseDisjoint id) (db : (B : Set (Set Tick)).PairwiseDisjoint id)
    (E : Finset (Set Tick × Set Tick)) (sub : E ⊆ A ×ˢ B)
    (ne : ∀ p ∈ E, (p.1 ∩ p.2).Nonempty) (hE : E.Nonempty) :
    ∃ p ∈ E, (∀ q ∈ E, q ≠ p → q.1 ≠ p.1) ∨ (∀ r ∈ E, r ≠ p → r.2 ≠ p.2) := by
  classical
  let witness (p : ↥E) : Tick := (ne p.val p.property).choose
  have hw (p : ↥E) : witness p ∈ p.val.1 ∩ p.val.2 := (ne p.val p.property).choose_spec
  obtain ⟨first, _, least⟩ := Finset.exists_min_image E.attach (fun p => time (witness p)) hE.attach
  let p := first.val
  have hp := first.property
  obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (sub hp)
  refine ⟨p, hp, ?_⟩
  by_cases hleft : ∀ q ∈ E, q ≠ p → q.1 ≠ p.1
  · exact Or.inl hleft
  right
  push Not at hleft
  obtain ⟨q, hq, hqp, hqA⟩ := hleft
  intro r hr hrp hrB
  have hqB : q.2 ≠ p.2 := fun eq => hqp (Prod.ext hqA eq)
  have hrA : r.1 ≠ p.1 := fun eq => hrp (Prod.ext eq hrB)
  let q' : ↥E := ⟨q, hq⟩
  let r' : ↥E := ⟨r, hr⟩
  have hqMin := least q' (Finset.mem_attach E q')
  have hrMin := least r' (Finset.mem_attach E r')
  have hqx : witness q' ∈ p.1 := hqA ▸ (hw q').1
  have hrx : witness r' ∈ p.2 := hrB ▸ (hw r').2
  rcases le_total (time (witness q')) (time (witness r')) with hqr | hrq
  · have same := (ha p.1 hpA).fixed _ (hw first).1 _ hqx
    have hqInP := (hb p.2 hpB).between _ (hw first).2 _ hrx _ same hqMin hqr
    exact Set.disjoint_left.mp
      (db (Finset.mem_product.mp (sub hq)).2 hpB hqB) (hw q').2 hqInP
  · have same := (hb p.2 hpB).fixed _ (hw first).2 _ hrx
    have hrInP := (ha p.1 hpA).between _ (hw first).1 _ hqx _ same hrMin hrq
    exact Set.disjoint_left.mp
      (da (Finset.mem_product.mp (sub hr)).1 hpA hrA) (hw r').1 hrInP

private theorem band_refinement (A B : Finset (Set Tick))
    (ha : ∀ I ∈ A, Band I) (hb : ∀ J ∈ B, Band J)
    (da : (A : Set (Set Tick)).PairwiseDisjoint id) (db : (B : Set (Set Tick)).PairwiseDisjoint id)
    (E : Finset (Set Tick × Set Tick)) (sub : E ⊆ A ×ˢ B)
    (ne : ∀ p ∈ E, (p.1 ∩ p.2).Nonempty) : E.card ≤ A.card + B.card := by
  classical
  induction E using Finset.strongInductionOn generalizing A B with
  | _ E ih =>
    by_cases hE : E.Nonempty
    · obtain ⟨p, hp, unused⟩ := unused_band_coordinate A B ha hb da db E sub ne hE
      obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (sub hp)
      have smaller := Finset.erase_ssubset hp
      have ec := Finset.card_erase_add_one hp
      have rest : ∀ q ∈ E.erase p, (q.1 ∩ q.2).Nonempty :=
        fun q hq => ne q (Finset.mem_of_mem_erase hq)
      rcases unused with left | right
      · have incl : E.erase p ⊆ A.erase p.1 ×ˢ B := by
          intro q hq
          obtain ⟨hqp, hqE⟩ := Finset.mem_erase.mp hq
          obtain ⟨qA, qB⟩ := Finset.mem_product.mp (sub hqE)
          exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨left q hqE hqp, qA⟩, qB⟩
        have bound := ih (E.erase p) smaller (A.erase p.1) B
          (fun I hi => ha I (Finset.mem_of_mem_erase hi)) hb
          (da.subset (Finset.erase_subset p.1 A)) db incl rest
        have ac := Finset.card_erase_add_one hpA
        omega
      · have incl : E.erase p ⊆ A ×ˢ B.erase p.2 := by
          intro q hq
          obtain ⟨hqp, hqE⟩ := Finset.mem_erase.mp hq
          obtain ⟨qA, qB⟩ := Finset.mem_product.mp (sub hqE)
          exact Finset.mem_product.mpr ⟨qA, Finset.mem_erase.mpr ⟨right q hqE hqp, qB⟩⟩
        have bound := ih (E.erase p) smaller A (B.erase p.2)
          ha (fun I hi => hb I (Finset.mem_of_mem_erase hi))
          da (db.subset (Finset.erase_subset p.2 B)) incl rest
        have bc := Finset.card_erase_add_one hpB
        omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

theorem band_overlay {F G : Set (Set Tick)} (a : Pieces F) (b : Pieces G) :
    Pieces (overlap F G) ∧ (overlap F G).ncard ≤ F.ncard + G.ncard := by
  classical
  let A := a.finite.toFinset
  let B := b.finite.toFinset
  let E := (A ×ˢ B).filter fun p => (p.1 ∩ p.2).Nonempty
  let intersect (p : Set Tick × Set Tick) := p.1 ∩ p.2
  have img : overlap F G = intersect '' (E : Set (Set Tick × Set Tick)) := by
    ext K
    constructor
    · rintro ⟨ne, I, hi, J, hj, rfl⟩
      exact ⟨(I, J), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨a.finite.mem_toFinset.mpr hi, b.finite.mem_toFinset.mpr hj⟩, ne⟩, rfl⟩
    · rintro ⟨⟨I, J⟩, hp, rfl⟩
      obtain ⟨hAB, ne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hAB
      exact ⟨ne, I, a.finite.mem_toFinset.mp hi, J, b.finite.mem_toFinset.mp hj, rfl⟩
  have subA : (A : Set (Set Tick)) ⊆ F := fun _ h => a.finite.mem_toFinset.mp h
  have subB : (B : Set (Set Tick)) ⊆ G := fun _ h => b.finite.mem_toFinset.mp h
  have count := band_refinement A B (fun I h => a.band I (subA h)) (fun J h => b.band J (subB h))
    (a.apart.subset subA) (b.apart.subset subB) E (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have fin : (overlap F G).Finite := img ▸ E.finite_toSet.image intersect
  refine ⟨⟨fin, ?_, ?_⟩, ?_⟩
  · rintro K ⟨ne, I, hi, J, hj, rfl⟩
    have hI := a.band I hi
    have hJ := b.band J hj
    exact ⟨ne, fun x hx y hy => hI.fixed x hx.1 y hy.1,
      fun x hx y hy z copy lower upper =>
        ⟨hI.between x hx.1 y hy.1 z copy lower upper, hJ.between x hx.2 y hy.2 z copy lower upper⟩⟩
  · rintro K ⟨_, I, hi, J, hj, rfl⟩ K' ⟨_, I', hi', J', hj', rfl⟩ ne
    by_cases same : I = I'
    · have diff : J ≠ J' := fun eq => ne (congrArg₂ (· ∩ ·) same eq)
      exact (b.apart hj hj' diff).mono Set.inter_subset_right Set.inter_subset_right
    · exact (a.apart hi hi' same).mono Set.inter_subset_left Set.inter_subset_left
  · rw [img]
    apply (Set.ncard_image_le E.finite_toSet).trans
    rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card F a.finite, Set.ncard_eq_toFinset_card G b.finite]
    exact count

end Lax610153Proofs
