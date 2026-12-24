import Lax610153Proofs.SpineContacts
import Lax610153Proofs.Clearance
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ} {O : Region}
  {G : Choice} {a b c l r y : ℝ} {i j : ι}

/-- Pick a side facing away from any lower endpoint at c. Distinct
endpoint heights rule out an upper endpoint at c in this case. Thus
the move can avoid gaining even one new transverse contact. -/
theorem move_support (hF : Free S A B) {V : Set ℝ} (hV : IsOpen V) (hc : c ∈ V)
    (G : Choice) :
    ∃ y ∈ V, y ∉ (G.ys : Set ℝ) ∪ levels S A ∧ y ≠ c ∧
      ∀ i ∈ A, (S i).vertical = true →
        (y ∈ Set.Ioo (S i).lo (S i).hi ↔ c ∈ Set.Ioo (S i).lo (S i).hi) := by
  let lower := ∃ i ∈ A, (S i).vertical = true ∧ (S i).lo = c
  obtain ⟨y, hy, hout, hl, hr, cmp⟩ :=
    perturb_level hV hc (G.ys.finite_toSet.union (levels_finite S A)) lower
  have hne : y ≠ c := by
    by_cases h : lower
    · exact (hl h).ne
    · exact (hr h).ne'
  refine ⟨y, hy, hout, hne, ?_⟩
  intro i hi hv
  have he := vertical_ends hi hv
  have lo := cmp (S i).lo (Or.inr he.1)
  have up := cmp (S i).hi (Or.inr he.2.1)
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨lo.1 h.1, up.2 h.2⟩⟩
  · by_contra! h'
    rcases h'.eq_or_lt with e | lt
    · have hleft := hl ⟨i, hi, hv, e.symm⟩
      exact (not_lt.mpr h') (h.1.trans hleft)
    · exact (lt_asymm h.1 (lo.2 lt))
  · by_contra! h'
    rcases h'.eq_or_lt with e | lt
    · have hright := hr (by
        rintro ⟨j, hj, vj, ej⟩
        exact distinct_ends hF hj hi vj hv (ej.trans e.symm))
      exact (not_lt.mpr h') (hright.trans h.2)
    · exact lt_asymm h.2 (up.1 lt)

/-- Endpoints are chosen strictly inside the test and the frame, with
arbitrarily small overhang. This works also for one crossing. -/
theorem trim_ends (G : Choice) (S : ι → Segment) (A : Finset ι)
    {u v : ℝ} (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b)
    (hu' : u ∈ Set.Ioo B.x.lo B.x.hi) (hv' : v ∈ Set.Ioo B.x.lo B.x.hi) :
    ∃ l r : ℝ, a < l ∧ l < u ∧ u < l + G.tol ∧ B.x.lo < l ∧
      v < r ∧ r < b ∧ r < v + G.tol ∧ r < B.x.hi ∧
      l ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A ∧
      r ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A := by
  have hf := G.xs.finite_toSet.union (levels_finite (turn ∘ S) A)
  have hU : IsOpen (Set.Ioo a b ∩ Set.Ioo B.x.lo B.x.hi) := isOpen_Ioo.inter isOpen_Ioo
  obtain ⟨l, ⟨⟨hl, fl⟩, dl⟩, hleft, hlt, _, _⟩ := perturb_level
    (hU.inter (isOpen_Ioi (a := u - G.tol))) (c := u)
    ⟨⟨hu, hu'⟩, sub_lt_self u G.pos⟩ hf True
  obtain ⟨r, ⟨⟨hr, fr⟩, dr⟩, hright, _, hgt, _⟩ := perturb_level
    (hU.inter (isOpen_Iio (a := v + G.tol))) (c := v)
    ⟨⟨hv, hv'⟩, lt_add_of_pos_right v G.pos⟩ hf False
  exact ⟨l, r, hl.1, hlt trivial, sub_lt_iff_lt_add.mp dl, fl.1,
    hgt not_false, hr.2, dr, fr.2, hleft, hright⟩

/-- Shorten before moving. Only the original open test interval needs
clearance. Its endpoints and even its exterior portions can lie on or
outside the frame. The final spine keeps exactly the old crossings. -/
theorem shorten_and_perturb (hF : Free S A B) (hO : IsClosed O) (G : Choice)
    (clear : Clear O a b c) (hne : (crossings S A a b c).Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ l r y, a < l ∧ r < b ∧ y ≠ c ∧ |y - c| < δ ∧
      Admissible S A B O G l r y ∧ crossings S A l r y = crossings S A a b c := by
  let X := crossings S A a b c
  obtain ⟨i, hi, hmin⟩ := X.exists_min_image (fun t => (S t).level) hne
  obtain ⟨j, hj, hmax⟩ := X.exists_max_image (fun t => (S t).level) hne
  obtain ⟨hiA, ci⟩ := mem_crossings.mp hi
  obtain ⟨hjA, cj⟩ := mem_crossings.mp hj
  have pi := hF.inside i hiA (crossing_point ci)
  have pj := hF.inside j hjA (crossing_point cj)
  obtain ⟨l, r, al, li, dl, fl, jr, rb, dr, fr, gl, gr⟩ :=
    trim_ends (B := B) G S A ci.2.1 cj.2.1 pi.1 pj.1
  have lr : l < r := (li.trans_le (hmin j hj)).trans jr
  obtain ⟨V, op, vc, safe⟩ := spine_tube (l := l) (r := r) (c := c) hO
    (fun x hx => clear x ⟨al.trans_le hx.1, hx.2.trans_lt rb⟩)
  have hc : c ∈ V ∩ Set.Ioo B.y.lo B.y.hi ∩ Set.Ioo (c - δ) (c + δ) :=
    ⟨⟨vc, pi.2⟩, sub_lt_self c hδ, lt_add_of_pos_right c hδ⟩
  obtain ⟨y, ⟨⟨vy, fy⟩, dy⟩, gy, ne, kept⟩ :=
    move_support hF ((op.inter isOpen_Ioo).inter isOpen_Ioo) hc G
  have eq : crossings S A l r y = X := by
    ext t
    constructor
    · intro ht
      obtain ⟨htA, vt, xt, yt⟩ := mem_crossings.mp ht
      exact mem_crossings.mpr ⟨htA, vt, ⟨al.trans xt.1, xt.2.trans rb⟩,
        (kept t htA vt).mp yt⟩
    · intro ht
      obtain ⟨htA, vt, _, ct⟩ := mem_crossings.mp ht
      exact mem_crossings.mpr ⟨htA, vt, ⟨li.trans_le (hmin t ht), (hmax t ht).trans_lt jr⟩,
        (kept t htA vt).mpr ct⟩
  have dist : |y - c| < δ := by
    rw [abs_lt]
    constructor <;> linarith [dy.1, dy.2]
  refine ⟨l, r, y, al, rb, ne, dist, ⟨lr, ?_, ?_, gy, gl, gr, ?_, ?_, ?_⟩, eq⟩
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    have ez : z = y := hz
    subst z
    exact ⟨⟨fl.trans_le hx.1, hx.2.trans_lt fr⟩, fy⟩
  · apply Set.disjoint_left.mpr
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have ez : z = y := hz
    subst z
    exact safe y vy x hx
  · exact generic_hits (fun h => gy (Or.inr h)) (fun h => gl (Or.inr h)) (fun h => gr (Or.inr h))
  · rw [eq]
    exact ⟨i, hi, dl⟩
  · rw [eq]
    exact ⟨j, hj, dr⟩

end Lax610153Proofs
