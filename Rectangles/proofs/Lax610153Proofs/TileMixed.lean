import Lax610153Proofs.TileLabels

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}

private theorem only_frame (h : Diagram B D) (ne : D.Nonempty)
    (t : Tile B (walls B D E) R)
    (all : labelled B D E R t.size ⟨none,none,none,none⟩) : False := by
  obtain ⟨s,e,n,w⟩ := all
  change points _ ⊆ rim B at s e n w
  have lo := t.inside (show (R.x.lo,R.y.lo) ∈ boxSet R from
    ⟨⟨le_rfl,t.size.1.le⟩,le_rfl,t.size.2.le⟩)
  have hi := t.inside (show (R.x.hi,R.y.hi) ∈ boxSet R from
    ⟨⟨t.size.1.le,le_rfl⟩,t.size.2.le,le_rfl⟩)
  obtain ⟨x,lx,xr⟩ := exists_between t.size.1
  obtain ⟨y,by',yt⟩ := exists_between t.size.2
  have xb : x ∈ Set.Ioo B.x.lo B.x.hi := ⟨lo.1.1.trans_lt lx,xr.trans_le hi.1.2⟩
  have yb : y ∈ Set.Ioo B.y.lo B.y.hi := ⟨lo.2.1.trans_lt by',yt.trans_le hi.2.2⟩
  have l : R.x.lo ≤ B.x.lo := le_of_not_gt fun a =>
    (w (a := (R.x.lo,y)) ⟨rfl,by'.le,yt.le⟩).2 ⟨⟨a,lx.trans xb.2⟩,yb⟩
  have r : B.x.hi ≤ R.x.hi := le_of_not_gt fun a =>
    (e (a := (R.x.hi,y)) ⟨rfl,by'.le,yt.le⟩).2 ⟨⟨xb.1.trans xr,a⟩,yb⟩
  have b : R.y.lo ≤ B.y.lo := le_of_not_gt fun a =>
    (s (a := (x,R.y.lo)) ⟨⟨lx.le,xr.le⟩,rfl⟩).2 ⟨xb,a,by'.trans yb.2⟩
  have u : B.y.hi ≤ R.y.hi := le_of_not_gt fun a =>
    (n (a := (x,R.y.hi)) ⟨⟨lx.le,xr.le⟩,rfl⟩).2 ⟨xb,yb.1.trans yt,a⟩
  obtain ⟨i,hi'⟩ := ne
  have base : along i.bar i.bar.lo ∈ points i.bar := along_mem.mpr ⟨le_rfl,i.bar.length_pos.le⟩
  have hp := h.inside i hi' base
  exact Set.disjoint_left.mp t.empty
    ⟨⟨l.trans_lt hp.1.1,hp.1.2.trans_le r⟩,b.trans_lt hp.2.1,hp.2.2.trans_le u⟩
    (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi',base⟩)))

private theorem partner (m : SpinesOf D M) {i j k : Rod} (hi : i ∈ D) (hj : j ∈ D)
    (hk : k ∈ M) (a : i.label = k.label) (b : j.label = k.label)
    (dir : i.bar.vertical = j.bar.vertical) (ne : i.bar.level ≠ j.bar.level) :
    i.bar.vertical ≠ k.bar.vertical := by
  intro eq
  obtain ⟨u,hu,iu,first⟩ := m.tooth i hi
  obtain ⟨v,hv,jv,second⟩ := m.tooth j hj
  rw [m.labels hu hk (iu.symm.trans a)] at first
  rw [m.labels hv hk (jv.symm.trans b)] at second
  exact ne (congrArg (fun x : Rod => x.bar.level)
    ((first.resolve_right (not_not.mpr eq)).trans
      (second.resolve_right (not_not.mpr (dir.symm.trans eq))).symm))

theorem not_monochromatic (h : Diagram B D) (m : SpinesOf D M) (ne : D.Nonempty)
    (t : Tile B (walls B D E) R) (a : Option ℕ) :
    ¬labelled B D E R t.size ⟨a,a,a,a⟩ := by
  cases a with
  | none => exact only_frame h ne t
  | some a =>
    rintro ⟨⟨_,i,hi,ia,di,_⟩,⟨_,j,hj,ja,dj,_⟩,⟨_,k,hk,ka,dk,_⟩,⟨_,l,hl,la,dl,_⟩⟩
    obtain ⟨u,hu,iu,_⟩ := m.tooth i hi
    have au := ia.symm.trans iu
    have hor := partner m hi hk hu iu (ka.trans au) (di.1.trans dk.1.symm)
      (fun eq => t.size.2.ne (di.2.symm.trans (eq.trans dk.2)))
    have ver := partner m hl hj hu (la.trans au) (ja.trans au) (dl.1.trans dj.1.symm)
      (fun eq => t.size.1.ne (dl.2.symm.trans (eq.trans dj.2)))
    cases eq : u.bar.vertical with
    | false => exact hor (di.1.trans eq.symm)
    | true => exact ver (dl.1.trans eq.symm)

theorem tile_mixed_lower (h : Diagram B D) (m : SpinesOf D M) (ne : D.Nonempty)
    (t : Tile B (walls B D E) R) {a : Labels} (ha : labelled B D E R t.size a) :
    2 ≤ mixed a := by
  rcases a with ⟨s,e,n,w⟩
  change 2 ≤ changeAt s e + changeAt e n + changeAt n w + changeAt w s
  unfold changeAt
  split_ifs with h₁ h₂ h₃ h₄ <;> try decide
  all_goals
    subst_vars
    exact (not_monochromatic h m ne t _ ha).elim

end Lax610153Proofs
