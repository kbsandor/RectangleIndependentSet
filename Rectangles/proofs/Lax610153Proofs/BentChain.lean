import Lax610153Proofs.DirectedJoin
import Lax610153Proofs.BandGeometry
import Lax610153Proofs.PathGlue

/-!
# Perpendicular chains
The endpoints of an oriented strip form a strict pair in the product
order. At every join exactly one of the two endpoints is a start.
The finite path argument glues the actual sets and orders all contacts.
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}
variable {o l r : Point} {a : Dir} {v : Bool}

theorem bent_chain (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (both : ∀ v, HasAxis M (labelsOf (L R)) v) :
    ∃ o a l r, (∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v) ∧ Bent C L o a l r := by
  classical
  obtain ⟨o,a,axes,quadrant⟩ := chain_quadrant c ne hc hr both
  have strips (Q : Cell) (hq : Q ∈ C) := perp_step c ne (regular_sub hc hq)
    (by rw [← at_label_pair c ne hc hr hq]; exact both)
    (by rw [← at_label_pair c ne hc hr hq]; exact axes)
    (quadrant Q hq)
  choose! u v H using strips
  let s (Q : Cell) := chart o a (corner Q (u Q))
  let t (Q : Cell) := chart o a (corner Q (v Q))
  let piece (p q : Point) := chart o a ⁻¹' band p q
  have sub := block_sub c (Or.inl hc)
  have xmix (Q) (hq : Q ∈ C) := ((H Q hq).1 (u Q)).mpr (Or.inl rfl)
  have ymix (Q) (hq : Q ∈ C) := ((H Q hq).1 (v Q)).mpr (Or.inr rfl)
  have start : Set.InjOn s C := endpoints_injective c sub u True a o xmix
    (fun Q hq => iff_true_intro (H Q hq).2.1)
  have finish : Set.InjOn t C := endpoints_injective c sub v False a o ymix
    (fun Q hq => iff_false_intro (H Q hq).2.2.1)
  have more (Q) (hq : Q ∈ C) : strip o a Q (s Q) (t Q) := (H Q hq).2.2.2
  have step (Q) (hq : Q ∈ C) : s Q < t Q := (more Q hq).2.1
  have edge (Q) (hq : Q ∈ C) : boxSet Q = piece (s Q) (t Q) :=
    Set.ext (more Q hq).2.2.2.2.2
  have link (U : Set Cell) (su : U ⊆ C) (any : U.Nonempty) (neq : U ≠ C) :
      ∃ i ∈ U, ∃ j ∈ C, j ∉ U ∧ (t i = s j ∨ t j = s i) := by
    obtain ⟨i,hi,j,hj,nj,ij,d,e,hd,he,eq⟩ := chain_connected_link hc su any neq
    refine ⟨i,hi,j,hj,nj,?_⟩
    have mem := su hi
    rcases ((H i mem).1 d).mp hd with rfl | rfl <;>
      rcases ((H j hj).1 e).mp he with rfl | rfl
    · exact (ij (start mem hj (congrArg (chart o a) eq))).elim
    · exact Or.inr (congrArg (chart o a) eq.symm)
    · exact Or.inl (congrArg (chart o a) eq)
    · exact (ij (finish mem hj (congrArg (chart o a) eq))).elim
  have glue (i) (_hi : i ∈ C) (j) (hj : j ∈ C) (k) (_hk : k ∈ C)
      (eq : t i = s j) (le : s k ≤ s i) :
      piece (s k) (t i) ∪ boxSet j = piece (s k) (t j) := by
    have lt := (le.trans (step i _hi).le).trans eq.le
    rw [edge j hj,eq]
    unfold piece
    rw [← Set.preimage_union,band_union lt (step j hj).le]
  obtain ⟨i,hi,j,hj,area_eq,bounds,ord⟩ := path_glue (F.finite_toSet.subset sub) ⟨R,hr⟩
    s t boxSet piece step start finish edge glue link
  have full : s i < t j := lt_of_lt_of_le (step i hi) (bounds i hi).2
  have ls := (more i hi).1
  have rt := (more j hj).2.2.2
  have belong (p) (hp : p ∈ contactsOf C L) :
      ∃ k ∈ C, chart o a p = s k ∨ chart o a p = t k := by
    obtain ⟨k,hk,d,hd,rfl⟩ := hp
    refine ⟨k,hk,?_⟩
    rcases ((H k hk).1 d).mp hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have member (p) (hp : p ∈ contactsOf C L) :
      ∃ k ∈ C, s k ≤ chart o a p ∧ chart o a p ≤ t k := by
    obtain ⟨k,hk,eq⟩ := belong p hp
    refine ⟨k,hk,?_⟩
    rcases eq with h | h <;> rw [h] <;> simp [le_of_lt (step k hk)]
  refine ⟨o,a,s i,t j,axes,ls,⟨rt.1,rt.2.1⟩,full,?_,?_,?_,?_,?_⟩
  · refine ⟨⟨_,⟨i,hi,u i,xmix i hi,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨k,hk,lo,_⟩ := member _ hp
    exact (bounds k hk).1.trans lo
  · refine ⟨⟨_,⟨j,hj,v j,ymix j hj,rfl⟩,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨k,hk,_,up⟩ := member _ hp
    exact up.trans (bounds k hk).2
  · intro p hp q hq
    obtain ⟨k,hk,px⟩ := belong _ hp
    obtain ⟨m,hm,qy⟩ := belong _ hq
    have both {X Y : Cell} (hx : X ∈ C) (hy : Y ∈ C) {x y : Point}
        (dx : x = s X ∨ x = t X) (dy : y = s Y ∨ y = t Y) (le : t X ≤ s Y) : x ≤ y :=
      (dx.elim (fun h => h.le.trans (step X hx).le) Eq.le).trans
        (le.trans (dy.elim Eq.ge (fun h => (step Y hy).le.trans h.ge)))
    rcases ord k hk m hm with rfl | le | le
    · rcases px with eq | eq <;> rcases qy with eq' | eq' <;> rw [eq,eq'] <;>
        simp [le_of_lt (step k hk)]
    · exact Or.inl (both hk hm px qy le)
    · exact Or.inr (both hm hk qy px le)
  · change area C = piece (s i) (t j) at area_eq
    rw [area_eq]
    exact fun _ => Iff.rfl
  · obtain ⟨f,hf⟩ := chart_homeo o a
    have onto : Function.Surjective (chart o a) := by rw [← funext hf]; exact f.surjective
    change area C = piece (s i) (t j) at area_eq
    rw [area_eq,← band_regular ls full.le ⟨rt.1,rt.2.1⟩]
    exact Set.image_preimage_eq _ onto

end Lax610153Proofs
