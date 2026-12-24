import Lax610153.Ports
import Lax610153Proofs.TilePattern
import Lax610153Proofs.ChainLabels

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups
open Lax610153.Arms Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
open Lax610153.Fragments Lax610153.Ports

variable {D M : Set Rod} {i : Rod} {R : Cell} {l : Labels} {d e : Dir} {v : Bool}

private def across (d : Dir) (v : Bool) : Dir :=
  if v then (!d.1, d.2) else (d.1, !d.2)

private theorem across_sign (d : Dir) (v : Bool) :
    sign (across d v) v = !sign d v := by
  cases v <;> rfl

private theorem across_keeps (d : Dir) (v : Bool) :
    sign (across d v) (!v) = sign d (!v) := by
  cases v <;> rfl

private theorem across_ne (d : Dir) (v : Bool) : sign (across d v) v ≠ sign d v := by
  rw [across_sign]
  cases sign d v <;> decide

private theorem equal_from_signs (a : sign d v = sign e v)
    (b : sign d (!v) = sign e (!v)) : d = e := by
  cases v
  · exact Prod.ext b a
  · exact Prod.ext a b

private theorem same_side_name (h : sign d v = sign e v) : nameAt l d v = nameAt l e v := by
  cases v <;> simp [sign, nameAt, horizontal, vertical] at h ⊢ <;> rw [h]

private theorem different_side_coord (r : proper R) (h : sign d v ≠ sign e v) :
    coord (corner R d) v ≠ coord (corner R e) v := by
  cases v
  · change d.2 ≠ e.2 at h
    change edge R.y d.2 ≠ edge R.y e.2
    cases hd : d.2 <;> cases he : e.2 <;> simp_all [edge, r.2.ne, r.2.ne']
  · change d.1 ≠ e.1 at h
    change edge R.x d.1 ≠ edge R.x e.1
    cases hd : d.1 <;> cases he : e.1 <;> simp_all [edge, r.1.ne, r.1.ne']

private theorem other_is_pure {a : Dir} (two : mixed l = 2) (hd : MixedAt l d)
    (he : MixedAt l e) (ne : d ≠ e) (ad : a ≠ d) (ae : a ≠ e) : ¬ MixedAt l a := by
  obtain ⟨f, k, _, config, _⟩ := two_changes two
  intro ha
  have h₁ := (config d).mp hd
  have h₂ := (config e).mp he
  have h₃ := (config a).mp ha
  grind

private theorem pure_side_names (hd : ¬ MixedAt l d) (v : Bool) :
    nameAt l d v = nameAt l d (!v) := by
  have eq : horizontal l d = vertical l d := not_ne_iff.mp hd
  cases v <;> simp [nameAt, eq]

private theorem pure_port_coord (m : SpinesOf D M) (hi : i ∈ M) (g : LocalRule M R l)
    (pure : ¬ MixedAt l d) (lab : nameAt l d i.bar.vertical = some i.label) :
    coord (corner R d) i.bar.vertical = i.bar.level := by
  have both : ∀ v, nameAt l d v = some i.label := by
    intro v
    have eq : horizontal l d = vertical l d := not_ne_iff.mp pure
    cases hi' : i.bar.vertical <;> cases v <;> simp_all [nameAt]
  have from_axis (v : Bool) (h : onSpine M R l d v) :
      coord (corner R d) i.bar.vertical = i.bar.level := by
    obtain ⟨j, hj, name, dir, eq⟩ := h
    have ji := m.labels hj hi (Option.some.inj (name.trans (both v)))
    subst j
    rw [dir]
    exact eq.symm
  exact ((g d).1 pure).elim (from_axis false) (from_axis true)

private theorem bool_cover {a b : Bool} (ne : a ≠ b) (c : Bool) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem port_forces_opposite (m : SpinesOf D M) (hi : i ∈ M) (r : proper R)
    (g : LocalRule M R l) (two : mixed l = 2) (hd : MixedAt l d) (he : MixedAt l e)
    (ne : d ≠ e) {c : Dir} (side : nameAt l c i.bar.vertical = some i.label) :
    sign d (!i.bar.vertical) ≠ sign e (!i.bar.vertical) := by
  let v := i.bar.vertical
  change sign d (!v) ≠ sign e (!v)
  intro eq
  let a := across d (!v)
  let b := across e (!v)
  have cross_a : sign a (!v) ≠ sign d (!v) := across_ne d (!v)
  have cross_b : sign b (!v) ≠ sign e (!v) := across_ne e (!v)
  have va : sign a v = sign d v := by simpa [a] using across_keeps d (!v)
  have vb : sign b v = sign e v := by simpa [b] using across_keeps e (!v)
  have ab : sign a (!v) = sign b (!v) := by
    simpa only [a, b, across_sign] using congrArg Bool.not eq
  have ap : ¬ MixedAt l a := other_is_pure two hd he ne
    (fun h => cross_a (congrArg (fun q => sign q (!v)) h))
    (fun h => cross_a ((congrArg (fun q => sign q (!v)) h).trans eq.symm))
  have bp : ¬ MixedAt l b := other_is_pure two hd he ne
    (fun h => cross_b ((congrArg (fun q => sign q (!v)) h).trans eq))
    (fun h => cross_b (congrArg (fun q => sign q (!v)) h))
  have diff : sign a v ≠ sign b v := fun same =>
    ne (equal_from_signs (va.symm.trans (same.trans vb)) eq)
  have names : nameAt l a v = nameAt l b v :=
    (pure_side_names ap v).trans ((same_side_name ab).trans (pure_side_names bp v).symm)
  have la : nameAt l a v = some i.label := by
    rcases bool_cover diff (sign c v) with ca | cb
    · exact (same_side_name ca).symm.trans side
    · exact names.trans ((same_side_name cb).symm.trans side)
  exact different_side_coord r diff
    ((pure_port_coord m hi g ap la).trans (pure_port_coord m hi g bp (names.symm.trans la)).symm)

private theorem opposite_forces_port (two : mixed l = 2) (lab : some i.label ∈ labelsOf l)
    (hd : MixedAt l d) (he : MixedAt l e) (ne : sign d (!i.bar.vertical) ≠ sign e (!i.bar.vertical)) :
    ∃ a, nameAt l a i.bar.vertical = some i.label := by
  by_contra miss
  have on_other (a : Dir) (ha : MixedAt l a) : nameAt l a (!i.bar.vertical) = some i.label := by
    have present := lab
    rw [pair_labels two ha, pairAt, Set.mem_insert_iff, Set.mem_singleton_iff] at present
    cases iv : i.bar.vertical
    · exact (present.resolve_left (fun eq => miss ⟨a, by simpa [iv, nameAt] using eq.symm⟩)).symm
    · exact (present.resolve_right (fun eq => miss ⟨a, by simpa [iv, nameAt] using eq.symm⟩)).symm
  have allMixed (a : Dir) : MixedAt l a := by
    have name : nameAt l a (!i.bar.vertical) = some i.label := by
      rcases bool_cover ne (sign a (!i.bar.vertical)) with ad | ae
      · exact (same_side_name ad).trans (on_other d hd)
      · exact (same_side_name ae).trans (on_other e he)
    have diff : nameAt l a i.bar.vertical ≠ nameAt l a (!i.bar.vertical) :=
      fun eq => miss ⟨a, eq.trans name⟩
    cases iv : i.bar.vertical
    · simpa [iv, nameAt, MixedAt] using diff
    · simpa [iv, nameAt, MixedAt, ne_comm] using diff
  have sw : l.south ≠ l.west := allMixed (true, true)
  have se : l.south ≠ l.east := allMixed (false, true)
  have nw : l.north ≠ l.west := allMixed (true, false)
  have en : l.east ≠ l.north := (allMixed (false, false)).symm
  simp [mixed, changeAt, se, en, nw, sw.symm] at two

/-- A tile has a side with its spine's label in that spine's direction exactly
when its two mixed corners span the tile along the spine. -/
theorem port_pattern (m : SpinesOf D M) (hi : i ∈ M) (r : proper R)
    (g : LocalRule M R l) (two : mixed l = 2) (lab : some i.label ∈ labelsOf l)
    (hd : MixedAt l d) (he : MixedAt l e) (ne : d ≠ e) :
    (∃ a, nameAt l a i.bar.vertical = some i.label) ↔
      sign d (!i.bar.vertical) ≠ sign e (!i.bar.vertical) := by
  refine ⟨?_, opposite_forces_port two lab hd he⟩
  rintro ⟨a, side⟩
  exact port_forces_opposite m hi r g two hd he ne side

end Lax610153Proofs
