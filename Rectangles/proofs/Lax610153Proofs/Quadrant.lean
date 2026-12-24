import Lax610153.ChainShapes
import Lax610153Proofs.PanelTheorem
import Lax610153Proofs.ChartStrip

/-!
# The two axes determine a single reflected quadrant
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

theorem at_label_pair (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C) (hq : Q ∈ C) :
    labelsOf (L R) = labelsOf (L Q) :=
  chain_labels c (G := good B M E L F) (fun _ h => h.1)
    (fun _ h => good_two c ne h) hc R hr Q hq

theorem axis_unique_both (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F) (both : ∀ v, HasAxis M (labelsOf (L R)) v)
    {x y : ℝ} (ax : axisOf M (labelsOf (L R)) v x) (ay : axisOf M (labelsOf (L R)) v y) :
    x = y := by
  obtain ⟨n,hn,i,hi,li,vi,xi⟩ := ax
  obtain ⟨m,hm,j,hj,lj,vj,yj⟩ := ay
  obtain ⟨_,p,hp,k,hk,lk,vk,_⟩ := both (!v)
  have diff (s : Rod) (hs : s ∈ M) (vs : s.bar.vertical = v) : some s.label ≠ p := by
    intro eq
    have same := c.spines.labels hs hk (Option.some.inj (eq.trans lk.symm))
    rw [same,vk] at vs
    cases v <;> contradiction
  have np : n ≠ p := by rw [← li]; exact diff i hi vi
  have mp : m ≠ p := by rw [← lj]; exact diff j hj vj
  have two := good_two c ne hr
  obtain ⟨d,_,_,cls,_⟩ := two_changes two
  rw [pair_labels two ((cls d).mpr (Or.inl rfl))] at hn hm hp
  simp only [pairAt,Set.mem_insert_iff,Set.mem_singleton_iff] at hn hm hp
  have nm : n = m := by grind
  have same := c.spines.labels hi hj (Option.some.inj (li.trans (nm.trans lj.symm)))
  rw [← xi, ← yj, same]

theorem chain_quadrant (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) (hr : R ∈ C)
    (both : ∀ v, HasAxis M (labelsOf (L R)) v) :
    ∃ o : Point, ∃ a : Dir,
      (∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v) ∧
      ∀ Q ∈ C, ∀ z ∈ boxSet Q, 0 ≤ (chart o a z).1 ∧ 0 ≤ (chart o a z).2 := by
  let A := labelsOf (L R)
  let o : Point := (center M A true, center M A false)
  have axes (v : Bool) (x : ℝ) (ax : axisOf M A v x) : x = coord o v := by
    have e := axis_unique_both c ne (regular_sub hc hr) both ax (center_spec (both v))
    cases v <;> exact e
  have choose (v : Bool) : ∃ b : Bool, ∀ Q ∈ C, ∀ z ∈ boxSet Q, 0 ≤ rel (coord o v) b (coord z v) := by
    obtain ⟨x,ax⟩ := both v
    have eq := axes v x ax
    obtain ⟨n,hn,i,hi,lab,vert,level⟩ := ax
    rw [← lab] at hn
    have side := chain_bank c ne hc hi hr hn
    rw [← eq,← level,← vert]
    rcases side with pos | neg
    · exact ⟨true, fun Q hQ z hz => sub_nonneg.mpr (pos Q hQ z hz)⟩
    · exact ⟨false, fun Q hQ z hz => sub_nonneg.mpr (neg Q hQ z hz)⟩
  obtain ⟨b,hb⟩ := choose true
  obtain ⟨f,hf⟩ := choose false
  exact ⟨o,(b,f),axes,fun Q hQ z hz => ⟨hb Q hQ z hz,hf Q hQ z hz⟩⟩

private theorem side_strip (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (quadrant : ∀ z ∈ boxSet R, 0 ≤ (chart o a z).1 ∧ 0 ≤ (chart o a z).2)
    (hd : MixedAt (L R) d) (he : MixedAt (L R) e) (de : d ≠ e)
    (same : sign d v = sign e v) (go : sign d (!v) = sign a (!v)) :
    insideDir a d ∧ ¬ insideDir a e ∧ strip o a R (chart o a (corner R d)) (chart o a (corner R e)) := by
  have diff : sign d (!v) ≠ sign e (!v) := by
    intro h
    apply de
    cases v
    · exact Prod.ext h same
    · exact Prod.ext same h
  have sz := ((c.tiles R).mp hr.1).size
  have two := good_two c ne hr
  have ax := same_side_axis c.spines sz (good_rule c hr) two hd he de same
  rw [← pair_labels two hd] at ax
  have eq := axes _ _ ax
  apply chart_strip sz quadrant same diff _ go
  cases v <;> exact eq

theorem perp_step (c : Plan B D M E F L) (ne : M.Nonempty)
    (hr : R ∈ good B M E L F) (both : ∀ v, HasAxis M (labelsOf (L R)) v)
    (axes : ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v)
    (quadrant : ∀ z ∈ boxSet R, 0 ≤ (chart o a z).1 ∧ 0 ≤ (chart o a z).2) :
    ∃ d e, (∀ f, MixedAt (L R) f ↔ f = d ∨ f = e) ∧
      insideDir a d ∧ ¬ insideDir a e ∧
      strip o a R (chart o a (corner R d)) (chart o a (corner R e)) := by
  have two := good_two c ne hr
  obtain ⟨d,e,de,cls,_⟩ := two_changes two
  have hd := (cls d).mpr (Or.inl rfl)
  have he := (cls e).mpr (Or.inr rfl)
  obtain ⟨w,hw,eq⟩ := (corner_mixed_iff c hr.1 d).mp hd
  obtain ⟨u,out⟩ := good_outgoing c hr hw eq.symm
  obtain ⟨y,other⟩ := both w.tip.rod.bar.vertical
  rw [pair_labels two hd] at other
  have adj := no_diagonal c.spines (good_rule c hr) two hd he out other
  obtain ⟨v,same⟩ : ∃ v, sign d v = sign e v := adj.elim
    (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  by_cases go : sign d (!v) = sign a (!v)
  · exact ⟨d,e,cls,side_strip c ne hr axes quadrant hd he de same go⟩
  have go' : sign e (!v) = sign a (!v) := by
    have diff : sign d (!v) ≠ sign e (!v) := by
      intro h
      apply de
      cases v
      · exact Prod.ext h same
      · exact Prod.ext same h
    exact (Bool.eq_not_of_ne (Ne.symm diff)).trans (Bool.eq_not_of_ne (Ne.symm go)).symm
  exact ⟨e,d, fun f => (cls f).trans or_comm,side_strip c ne hr axes quadrant he hd de.symm same.symm go'⟩

end Lax610153Proofs
