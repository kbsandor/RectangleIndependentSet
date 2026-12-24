import Lax610153.Ports
import Lax610153Proofs.BlockCount
import Lax610153Proofs.CornerSum

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Groups Lax610153.Mixed Lax610153.Sectors
open Lax610153.Patterns Lax610153.Arms Lax610153.Ports

private theorem mixed_jump {R : Cell} {l : Labels} {v : Bool} {d : Dir}
    (h : MixedAt l d) : coord (corner R d) (!v) ∈ jump R l v :=
  ⟨d, d, h, h, le_rfl, le_rfl⟩

private theorem jump_between {R : Cell} {l : Labels} {v : Bool} {d e : Dir}
    (classified : ∀ a, MixedAt l a ↔ a = d ∨ a = e) :
    jump R l v = Set.Icc
      (min (coord (corner R d) (!v)) (coord (corner R e) (!v)))
      (max (coord (corner R d) (!v)) (coord (corner R e) (!v))) := by
  let x := coord (corner R d) (!v)
  let y := coord (corner R e) (!v)
  have within {a : Dir} (ha : MixedAt l a) :
      min x y ≤ coord (corner R a) (!v) ∧ coord (corner R a) (!v) ≤ max x y := by
    rcases (classified a).mp ha with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hd := (classified d).mpr (Or.inl rfl)
  have he := (classified e).mpr (Or.inr rfl)
  ext t
  constructor
  · rintro ⟨a, b, ha, hb, ht⟩
    exact ⟨(within ha).1.trans ht.1, ht.2.trans (within hb).2⟩
  · change t ∈ Set.Icc (min x y) (max x y) → t ∈ jump R l v
    intro ht
    rcases le_total x y with order | order
    · exact ⟨d, e, hd, he, by simpa only [min_eq_left order, max_eq_right order] using ht⟩
    · exact ⟨e, d, he, hd, by simpa only [min_eq_right order, max_eq_left order] using ht⟩

theorem jump_interval {G C : Set Cell} {L : Cell → Labels} (hc : C ∈ chains G (Join L))
    (two : ∀ R ∈ G, mixed (L R) = 2) (v : Bool) :
    (⋃ R ∈ C, jump R (L R) v).OrdConnected := by
  obtain ⟨z, _, rfl⟩ := hc
  let : Std.Symm (fun i j => i ∈ G ∧ j ∈ G ∧ Join L i j) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, join_symmetric L h.2.2⟩⟩
  apply IsPreconnected.ordConnected
  apply IsPreconnected.biUnion_of_reflTransGen
  · intro R hR
    obtain ⟨_, _, _, classified, _⟩ := two_changes (two R hR.1)
    rw [jump_between classified]
    exact isPreconnected_Icc
  · intro i hi j hj
    have path := (symm hi.2).trans hj.2
    clear hj
    induction path with
    | refl => exact .refl
    | @tail u w prior step ih =>
      have hu : u ∈ chain G (Join L) z := ⟨step.1, hi.2.trans prior⟩
      obtain ⟨_, d, e, hd, he, eq⟩ := step.2.2
      have joint : (jump u (L u) v ∩ jump w (L w) v).Nonempty := by
        refine ⟨coord (corner u d) (!v), mixed_jump hd, ?_⟩
        rw [eq]
        exact mixed_jump he
      exact ih.tail ⟨joint, hu⟩

private theorem projected_corner (R : Cell) (d : Dir) (v : Bool) :
    coord (corner R d) (!v) = edge (normalAxis R (!v)) (sign d (!v)) := by
  cases v <;> rfl

theorem jump_span {R : Cell} {l : Labels} {v : Bool} (r : proper R)
    (two : mixed l = 2) {d e : Dir} (hd : MixedAt l d) (he : MixedAt l e) (ne : d ≠ e) :
    (sign d (!v) ≠ sign e (!v) → jump R l v = spanOf R v) ∧
    (sign d (!v) = sign e (!v) → jump R l v = {coord (corner R d) (!v)}) := by
  obtain ⟨a, b, _, corners, _⟩ := two_changes two
  have classified (f : Dir) : MixedAt l f ↔ f = d ∨ f = e := by
    rcases (corners d).mp hd with rfl | rfl <;> rcases (corners e).mp he with rfl | rfl
    · exact (ne rfl).elim
    · exact corners f
    · simpa only [or_comm] using corners f
    · exact (ne rfl).elim
  have ordered : (normalAxis R (!v)).lo ≤ (normalAxis R (!v)).hi := by
    cases v
    · exact r.1.le
    · exact r.2.le
  rw [jump_between classified]
  constructor
  · intro different
    rw [projected_corner, projected_corner]
    cases sd : sign d (!v) <;> cases se : sign e (!v) <;> simp [sd, se] at different
    all_goals simp [edge, spanOf, min_eq_left ordered, min_eq_right ordered,
      max_eq_right ordered, max_eq_left ordered]
  · intro same
    have eq : coord (corner R e) (!v) = coord (corner R d) (!v) := by
      rw [projected_corner, projected_corner, same]
    rw [eq, min_self, max_self, Set.Icc_self]

end Lax610153Proofs
