import Lax610153.ChainShapes
import Lax610153Proofs.PanelTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions Lax610153.Tiling
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed Lax610153.Atlas
open Lax610153.Arms Lax610153.Panels Lax610153.Ports Lax610153.Patterns
open Lax610153.Shapes Lax610153.ChainShapes

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {C : Set Cell}

theorem straight_of_section {v : Bool} {l r : ℝ} (c : Plan B D M E F L)
    (ne : M.Nonempty) (hc : C ∈ chains (good B M E L F) (Join L))
    (section_eq : CrossSection C v l r)
    (span : ∀ R ∈ C, jump R (L R) v = spanOf R v) :
    ∃ b t : ℝ, Straight C L v l r b t := by
  obtain ⟨Q, hQ⟩ := (grouped_tiling c).nonempty C (Or.inl hc)
  have subF : C ⊆ (F : Set Cell) := fun _ hR => (regular_sub hc hR).1
  have finiteC : C.Finite := F.finite_toSet.subset subF
  let P := (fun z => coord z (!v)) '' contactsOf C L
  let J := ⋃ R ∈ C, jump R (L R) v
  have finiteContacts : (contactsOf C L).Finite := by
    let cornerOf (z : Incidence) := corner z.1 z.2
    have all := (finiteC.prod (Set.finite_univ (α := Dir))).image cornerOf
    apply all.subset
    rintro _ ⟨R, hR, d, _, rfl⟩
    exact ⟨(R, d), ⟨hR, Set.mem_univ d⟩, rfl⟩
  have finiteP : P.Finite := finiteContacts.image _
  have projected {R : Cell} (hR : R ∈ C) {d : Dir} (hd : MixedAt (L R) d) :
      coord (corner R d) (!v) ∈ P :=
    ⟨corner R d, ⟨R, hR, d, hd, rfl⟩, rfl⟩
  have anyP : P.Nonempty := by
    obtain ⟨d, _, _, classified, _⟩ := two_changes (good_two c ne (regular_sub hc hQ))
    exact ⟨_, projected hQ ((classified d).mpr (Or.inl rfl))⟩
  obtain ⟨b, hb, least⟩ := P.exists_min_image id finiteP anyP
  obtain ⟨t, ht, greatest⟩ := P.exists_max_image id finiteP anyP
  have inJump : P ⊆ J := by
    rintro _ ⟨_, ⟨R, hR, d, hd, rfl⟩, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨R, hR, d, d, hd, hd, le_rfl, le_rfl⟩
  have interval : J = Set.Icc b t := by
    have ord : J.OrdConnected := jump_interval hc (fun _ hR => good_two c ne hR) v
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨R, hR, d, e, hd, he, bounds⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨(least _ (projected hR hd)).trans bounds.1,
        bounds.2.trans (greatest _ (projected hR he))⟩
    · exact ord.out (inJump hb) (inJump ht)
  have properAxis (a : Bool) :
      (normalAxis Q a).lo < (normalAxis Q a).hi := by
    have h := ((c.tiles Q).mp (subF hQ)).size
    cases a
    · exact h.2
    · exact h.1
  have width : l < r := by
    obtain ⟨left, right⟩ := section_eq Q hQ
    simpa only [left, right] using properAxis v
  have height : b < t := by
    have h := properAxis (!v)
    have incl {y : ℝ} (hy : y ∈ spanOf Q v) : y ∈ Set.Icc b t :=
      interval ▸ (Set.mem_iUnion₂.mpr ⟨Q, hQ, (span Q hQ).symm ▸ hy⟩ : y ∈ J)
    have lower := incl (show (normalAxis Q (!v)).lo ∈ spanOf Q v from ⟨le_rfl, h.le⟩)
    have upper := incl (show (normalAxis Q (!v)).hi ∈ spanOf Q v from ⟨h.le, le_rfl⟩)
    exact lower.1.trans_lt (h.trans_le upper.2)
  have tileSection (R : Cell) (hR : R ∈ C) (p : Point) :
      p ∈ boxSet R ↔ coord p v ∈ Set.Icc l r ∧ coord p (!v) ∈ jump R (L R) v := by
    obtain ⟨left, right⟩ := section_eq R hR
    have cross : Set.Icc (normalAxis R v).lo (normalAxis R v).hi = Set.Icc l r := by
      rw [left, right]
    rw [span R hR, ← cross]
    cases v <;> simp only [boxSet, coord, spanOf, normalAxis, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Set.mem_prod, and_comm]
  refine ⟨b, t, width, height, section_eq, ⟨⟨hb, least⟩, ⟨ht, greatest⟩⟩, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨R, hR, hpR⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨cross, length⟩ := (tileSection R hR p).mp hpR
    exact ⟨cross, interval ▸ (Set.mem_iUnion₂.mpr ⟨R, hR, length⟩ : coord p (!v) ∈ J)⟩
  · rintro ⟨cross, length⟩
    have member : coord p (!v) ∈ J := interval.symm ▸ length
    obtain ⟨R, hR, hlength⟩ := Set.mem_iUnion₂.mp member
    exact Set.mem_iUnion₂.mpr ⟨R, hR, (tileSection R hR p).mpr ⟨cross, hlength⟩⟩

end Lax610153Proofs
