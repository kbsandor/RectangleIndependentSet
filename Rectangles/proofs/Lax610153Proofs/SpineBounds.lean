import Lax610153Proofs.Perturbation
import Lax610153Proofs.ComponentGaps

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ} {O : Region}
  {G : Choice} {a b c l r y : ℝ} {i j : ι}

variable {d k : ℕ}

private theorem at_most_one {α : Type} {D : ι → Set α}
    (hs : (A : Set ι).PairwiseDisjoint D) (p : α)
    [DecidablePred (fun i => p ∈ D i)] :
    (A.filter (fun i => p ∈ D i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hi, pi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, pj⟩ := Finset.mem_filter.mp hj
  exact by_contra fun h => Set.disjoint_left.mp (hs hi hj h) pi pj

/-- A test consisting of a single point meets at most one free segment. -/
theorem point_contact_bound (hF : Free S A B) (p : Point) :
    (hits S A p.1 p.1 p.2).card ≤ 1 := by
  classical
  refine le_trans (Finset.card_le_card ?_) (at_most_one hF.separate p)
  intro i hi
  obtain ⟨hi, x, hx, hp⟩ := mem_hits.mp hi
  have he := le_antisymm hx.2 hx.1
  subst x
  exact Finset.mem_filter.mpr ⟨hi, hp⟩

/-- At most one segment at either test endpoint, and at most one segment
with an endpoint height on the supporting line, including collinear ones. -/
theorem three_exceptions (hF : Free S A B) (a b c : ℝ) :
    (hits S A a b c).card ≤ (crossings S A a b c).card + 3 := by
  classical
  let E (x : ℝ) := A.filter fun i => (x, c) ∈ points (S i)
  let H := A.filter fun i => c ∈ heights (S i)
  have hE (x : ℝ) : (E x).card ≤ 1 := at_most_one hF.separate (x, c)
  have hH : H.card ≤ 1 := at_most_one hF.distinctY c
  have sub : hits S A a b c ⊆ crossings S A a b c ∪ (E a ∪ (E b ∪ H)) := by
    intro i hi
    obtain ⟨hi, hm⟩ := mem_hits.mp hi
    simp only [Finset.mem_union, mem_crossings, E, H, Finset.mem_filter, hi, true_and]
    exact classify_contact hm
  have ha := Finset.card_union_le (E a) (E b ∪ H)
  have hb := Finset.card_union_le (E b) H
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := hE a
  have := hE b
  omega

/-- The stopping condition rules out d interior crossings even for
nongeneric probes whose endpoints may touch old combs. -/
theorem crossings_lt_threshold (hF : Free S A B) (hO : IsClosed O)
    (hd : 0 < d) (stop : Saturated S A B O G d) (clear : Clear O a b c) :
    (crossings S A a b c).card < d := by
  by_cases h : (crossings S A a b c).Nonempty
  · obtain ⟨l, r, y, _, _, _, _, legal, he⟩ :=
      shorten_and_perturb hF hO G clear h G.pos
    rw [← he]
    exact stop l r y legal
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact hd

theorem clear_hits_bound (hF : Free S A B) (hO : IsClosed O)
    (hd : 0 < d) (stop : Saturated S A B O G d) (clear : Clear O a b c) :
    (hits S A a b c).card ≤ d + 2 := by
  have := crossings_lt_threshold hF hO hd stop clear
  have := three_exceptions hF a b c
  omega

/-- Use one actual contact per free segment. A connected component in
the planar intersection projects to an interval, possibly a singleton.
The points with any one gap color lie on a clear subtest. -/
theorem component_hits_bound (hF : Free S A B) (hO : IsClosed O)
    (away : Away S A O) (hd : 0 < d) (stop : Saturated S A B O G d)
    (hk : AtMostComponents (O ∩ trace a b c) k) :
    (hits S A a b c).card ≤ (k + 1) * (d + 2) := by
  classical
  obtain ⟨C, size, hc, cov⟩ := slice_components O a b c k hk
  let Z := {x : ℝ | x ∈ Set.Icc a b ∧ (x, c) ∈ O}
  obtain ⟨color, empty⟩ := gap_colors (Z := Z) C hc cov
  have contact : ∀ i ∈ hits S A a b c, ∃ x ∈ Set.Icc a b, (x, c) ∈ points (S i) :=
    fun _ hi => (mem_hits.mp hi).2
  choose! x hx px using contact
  have outside (i) (hi : i ∈ hits S A a b c) : x i ∉ Z := by
    intro hz
    exact Set.disjoint_left.mp (away i (mem_hits.mp hi).1) (px i hi) hz.2
  refine le_trans (color_bound (hits S A a b c) x (n := d + 2) color ?_)
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ size))
  intro i hi j hj same
  have clear : Clear O (x i) (x j) c := by
    intro z hz hzo
    exact empty _ _ (outside i hi) (outside j hj) same z hz
      ⟨⟨(hx i hi).1.trans hz.1.le, hz.2.le.trans (hx j hj).2⟩, hzo⟩
  refine le_trans (Finset.card_le_card ?_) (clear_hits_bound hF hO hd stop clear)
  intro t ht
  obtain ⟨ht, range⟩ := Finset.mem_filter.mp ht
  exact mem_hits.mpr ⟨(mem_hits.mp ht).1, x t, range, px t ht⟩

end Lax610153Proofs
