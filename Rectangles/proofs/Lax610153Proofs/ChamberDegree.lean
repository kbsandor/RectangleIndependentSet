import Lax610153Proofs.NetCells
import Lax610153Proofs.NetParity
import Lax610153Proofs.FillEven

namespace Lax610153Proofs

open Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet

private theorem degree_pattern {a b c d : Prop}
    (nonempty : a ∨ b ∨ c ∨ d) (parity : (a ↔ b) ↔ (c ↔ d))
    (notFour : ¬ (a ∧ b ∧ c ∧ d)) :
    (a ∧ b ∧ ¬ c ∧ ¬ d) ∨ (a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (a ∧ ¬ b ∧ ¬ c ∧ d) ∨
      (¬ a ∧ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ d) ∨ (¬ a ∧ ¬ b ∧ c ∧ d) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all

private theorem even_degree_two {G : Net} (draw : Drawing G) {p : Site}
    (someEdge : p ∈ support G) (parity : evenAt G p)
    (notFour : ¬ (G p (east p) ∧ G p (west p) ∧ G p (north p) ∧ G p (south p))) :
    twoAt G p := by
  have directions (q : Site) : G p q ↔
      (q = east p ∧ G p (east p)) ∨ (q = west p ∧ G p (west p)) ∨
      (q = north p ∧ G p (north p)) ∨ (q = south p ∧ G p (south p)) := by
    constructor
    · intro hit
      rcases grid_neighbor_iff.mp (draw.unit hit) with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hit⟩
      · exact Or.inr (Or.inl ⟨rfl, hit⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hit⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hit⟩))
    · rintro (⟨rfl, hit⟩ | ⟨rfl, hit⟩ | ⟨rfl, hit⟩ | ⟨rfl, hit⟩) <;> exact hit
  have nonempty : G p (east p) ∨ G p (west p) ∨ G p (north p) ∨ G p (south p) := by
    obtain ⟨q, hq⟩ := someEdge
    rcases grid_neighbor_iff.mp (draw.unit hq) with rfl | rfl | rfl | rfl
    · exact Or.inl hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr hq))
  rcases degree_pattern nonempty parity notFour with
    ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ |
    ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩ | ⟨he, hw, hn, hs⟩
  · refine ⟨east p, west p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, west, Prod.ext_iff]
    omega
  · refine ⟨east p, north p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, north, Prod.ext_iff]
  · refine ⟨east p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [east, south, Prod.ext_iff]
  · refine ⟨west p, north p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [west, north, Prod.ext_iff]
  · refine ⟨west p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [west, south, Prod.ext_iff]
  · refine ⟨north p, south p, ?_, fun q => by simp [directions q, he, hw, hn, hs]⟩
    simp [north, south, Prod.ext_iff]
    omega

private theorem double_flip {a b c : Prop} (first : ¬ (a ↔ b)) (second : ¬ (b ↔ c)) :
    a ↔ c := by
  tauto

private theorem flip_mem {a b : Prop} (change : ¬ (a ↔ b)) (absent : ¬ a) : b := by
  tauto

private theorem chamber_not_four {C : Finset Site} {H : Net} (net : Drawing H)
    (ro : robust H) (face : chamber H C) (p : Site) :
    ¬ (edge C p (east p) ∧ edge C p (west p) ∧ edge C p (north p) ∧ edge C p (south p)) := by
  rintro ⟨ec, wc, nc, sc⟩
  have sub := chamber_boundary face net
  have ne : east p ≠ west p := by
    simp [east, west, Prod.ext_iff]
    omega
  obtain ⟨G, drawG, subG, evenG, atP⟩ :=
    through_pair net ro (sub _ _ ec) (sub _ _ wc) ne
  obtain ⟨W, rim⟩ := fill_even drawG evenG
  have subW : ∀ x y, edge W x y → H x y := by simpa only [rim] using subG
  have ew : edge W p (east p) := by
    rw [rim]
    exact (atP _).mpr (Or.inl rfl)
  have nw : ¬ edge W p (north p) := by
    rw [rim, atP]
    simp [east, west, north, Prod.ext_iff]
  have sw : ¬ edge W p (south p) := by
    rw [rim, atP]
    simp [east, west, south, Prod.ext_iff]
  have verticalFlip := (rim_east W p).mp ew
  have upperSame := Classical.not_not.mp ((rim_north W p).not.mp nw)
  have lowerSame := Classical.not_not.mp ((rim_south W p).not.mp sw)
  by_cases inNE : p ∈ C
  · have inSW := (double_flip ((rim_east C p).mp ec) ((rim_south C p).mp sc)).mp inNE
    exact verticalFlip ((shade_constant face subW inNE inSW).trans lowerSame.symm)
  · have inNW := flip_mem ((rim_north C p).mp nc) inNE
    have inSE := flip_mem ((rim_east C p).mp ec) inNE
    exact verticalFlip (upperSame.trans (shade_constant face subW inNW inSE))

/-- Every vertex of the boundary of a chamber has exactly two
incident boundary edges in a robust grid drawing. -/
theorem chamber_degree {C : Finset Site} {H : Net} (net : Drawing H)
    (ro : robust H) (face : chamber H C) : ∀ p ∈ support (edge C), twoAt (edge C) p := by
  intro p hp
  exact even_degree_two (grid_net C) hp (rim_even C p) (chamber_not_four net ro face p)

end Lax610153Proofs
