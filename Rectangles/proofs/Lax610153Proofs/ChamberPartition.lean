import Lax610153Proofs.NetCells

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet

private theorem uncut_flip {H : Net} {p q : Site} (move : uncut H p q) : uncut H q p := by
  unfold uncut neighbor cross at *
  tauto

private theorem chamber_reverse {H : Net} {p q : Site}
    (path : Relation.ReflTransGen (uncut H) p q) : Relation.ReflTransGen (uncut H) q p := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ move ih => exact ih.head (uncut_flip move)

private theorem uncut_occupancy {H : Net} {W : Finset Site}
    (part : ∀ p q, edge W p q → H p q) {p q : Site} (move : uncut H p q) :
    p ∈ W ↔ q ∈ W := by
  obtain ⟨adj, forbidden⟩ := move
  by_contra different
  apply forbidden
  rcases adj with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl,part _ _ ((rim_north _ _).mpr
      (by simpa [west,east,iff_comm] using different))⟩
  · exact Or.inr (Or.inl ⟨rfl,part _ _ ((rim_east _ _).mpr
      (by simpa [south,north,iff_comm] using different))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,part _ _ ((rim_north _ _).mpr
      (by simpa [west,east] using different))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,part _ _ ((rim_east _ _).mpr
      (by simpa [south,north] using different))⟩))

/-- The uncut reachability classes of occupied cells give all the
chambers of the drawing contained in the occupied mosaic. -/
theorem chamber_cover {H : Net} {W : Finset Site} (_net : Drawing H) (ne : W.Nonempty)
    (part : ∀ p q, edge W p q → H p q) :
    ∃ J : Finset (Finset Site), J.Nonempty ∧ (∀ C ∈ J, C ⊆ W ∧ chamber H C) ∧
      J.biUnion id = W ∧ (J : Set (Finset Site)).PairwiseDisjoint id := by
  classical
  let reach := Relation.ReflTransGen (uncut H)
  let group (p : Site) : Finset Site := W.filter (reach p)
  let J := W.image group
  have start {p : Site} (hp : p ∈ W) : p ∈ group p :=
    Finset.mem_filter.mpr ⟨hp,Relation.ReflTransGen.refl⟩
  have inW {p q : Site} (hq : q ∈ group p) : q ∈ W := (Finset.mem_filter.mp hq).1
  have along {p q : Site} (hq : q ∈ group p) : reach p q := (Finset.mem_filter.mp hq).2
  obtain ⟨p,hp⟩ := ne
  refine ⟨J,⟨group p,Finset.mem_image_of_mem _ hp⟩,?_⟩
  refine ⟨?_,?_,?_⟩
  · intro C hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨fun _ h => inW h,⟨⟨a,start ha⟩,?_,?_⟩⟩
    · intro u hu v hv
      exact (chamber_reverse (along hu)).trans (along hv)
    · intro u hu v move
      exact Finset.mem_filter.mpr ⟨(uncut_occupancy part move).mp (inW hu),
        (along hu).tail move⟩
  · ext q
    rw [Finset.mem_biUnion]
    refine ⟨?_,fun hq => ⟨group q,Finset.mem_image_of_mem _ hq,start hq⟩⟩
    rintro ⟨C,hC,hq⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    exact inW hq
  · intro C hC D hD neCD
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.disjoint_left.mpr (fun {x} hx hx' => neCD ?_)
    have ab : reach a b := (along hx).trans (chamber_reverse (along hx'))
    have ba : reach b a := chamber_reverse ab
    ext y
    exact ⟨fun hy => Finset.mem_filter.mpr ⟨inW hy,ba.trans (along hy)⟩,
      fun hy => Finset.mem_filter.mpr ⟨inW hy,ab.trans (along hy)⟩⟩

end Lax610153Proofs
