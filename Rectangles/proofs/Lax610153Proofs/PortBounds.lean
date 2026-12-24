import Lax610153.ChainShapes
import Lax610153Proofs.PanelTheorem

/-!
# Interior port coordinates lie strictly between the extreme contacts
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Groups
open Lax610153.Extensions Lax610153.Mixed Lax610153.Sectors Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Arms Lax610153.Ports
open Lax610153.Shapes Lax610153.ChainShapes

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {C : Set Cell} {i : Rod}

private theorem rel_coord (o : Point) (a : Dir) (p : Point) (v : Bool) :
    rel (coord o v) (sign a v) (coord p v) = coord (chart o a p) v := by
  cases v <;> rfl

private theorem project_le {p q : Point} (h : p ≤ q) (v : Bool) : coord p v ≤ coord q v := by
  cases v
  · exact h.2
  · exact h.1

private theorem rel_between {o l r x u v : ℝ} {a : Bool} (h : x ∈ Set.Icc u v)
    (hu : rel o a u ∈ Set.Icc l r) (hv : rel o a v ∈ Set.Icc l r) :
    rel o a x ∈ Set.Icc l r := by
  rcases h with ⟨h₁, h₂⟩
  rcases hu with ⟨hu₁, hu₂⟩
  rcases hv with ⟨hv₁, hv₂⟩
  cases a <;> simp only [rel, Bool.false_eq_true, if_false, if_true, Set.mem_Icc] at * <;>
    exact ⟨by linarith, by linarith⟩

private theorem rel_interior {S : Set ℝ} {o l r x : ℝ} {a : Bool}
    (h : ∀ y ∈ S, rel o a y ∈ Set.Icc l r) (hx : x ∈ interior S) :
    rel o a x ∈ Set.Ioo l r := by
  cases a
  · have sub : S ⊆ Set.Icc (o - r) (o - l) := by
      intro y hy
      obtain ⟨lo, hi⟩ := h y hy
      simp only [rel, Bool.false_eq_true, if_false] at lo hi
      exact ⟨by linarith, by linarith⟩
    have mid := interior_mono sub hx
    rw [interior_Icc] at mid
    simp only [rel, Bool.false_eq_true, if_false]
    exact ⟨by linarith [mid.2], by linarith [mid.1]⟩
  · have sub : S ⊆ Set.Icc (o + l) (o + r) := by
      intro y hy
      obtain ⟨lo, hi⟩ := h y hy
      simp only [rel, if_true] at lo hi
      exact ⟨by linarith, by linarith⟩
    have mid := interior_mono sub hx
    rw [interior_Icc] at mid
    simp only [rel, if_true]
    exact ⟨by linarith [mid.1], by linarith [mid.2]⟩

theorem port_bounds (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) {o : Point} {a : Dir} {l r : Point}
    (shape : Bent C L o a l r) (hi : i ∈ ports C M) {t : ℝ} (mid : t ∈ interior (port C i)) :
    let v := !i.bar.vertical
    rel (coord o v) (sign a v) t ∈ Set.Ioo (coord l v) (coord r v) := by
  let v := !i.bar.vertical
  change rel (coord o v) (sign a v) t ∈ Set.Ioo (coord l v) (coord r v)
  have contact_bound {R : Cell} {d : Dir} (hr : R ∈ C) (hd : MixedAt (L R) d) :
      rel (coord o v) (sign a v) (coord (corner R d) v) ∈ Set.Icc (coord l v) (coord r v) := by
    have image : chart o a (corner R d) ∈ chart o a '' contactsOf C L :=
      ⟨corner R d, ⟨R, hr, d, hd, rfl⟩, rfl⟩
    rw [rel_coord]
    exact ⟨project_le (shape.least.2 image) v, project_le (shape.greatest.2 image) v⟩
  apply rel_interior _ mid
  rintro x ⟨R, hr, face, hx⟩
  have goodR := regular_sub hc hr
  have size := ((c.tiles R).mp goodR.1).size
  have two := good_two c ne goodR
  obtain ⟨d, e, de, cl, _⟩ := two_changes two
  have hd := (cl d).mpr (Or.inl rfl)
  have he := (cl e).mpr (Or.inr rfl)
  have opp := (port_pattern c.spines hi.1 size (good_rule c goodR) two
    (port_label c ne hc hi hr) hd he de).mp ((faces_iff c goodR.1 hi.1).mp face)
  have range := (jump_span (v := i.bar.vertical) size two hd he de).1 opp
  rw [← range] at hx
  obtain ⟨f, g, hf, hg, between⟩ := hx
  exact rel_between between (contact_bound hr hf) (contact_bound hr hg)

end Lax610153Proofs
