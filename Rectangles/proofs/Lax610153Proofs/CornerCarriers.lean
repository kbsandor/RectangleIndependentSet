import Lax610153.Sectors
import Lax610153Proofs.MixedResults

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors

private theorem rim_transverse {B : Box ℝ} {s : Segment} (hs : points s ⊆ rim B) :
    if s.vertical then s.level = B.x.lo ∨ s.level = B.x.hi
    else s.level = B.y.lo ∨ s.level = B.y.hi := by
  let mid := (s.lo + s.hi) / 2
  have hm : mid ∈ Set.Ioo s.lo s.hi := by
    constructor <;> dsimp [mid] <;> linarith [s.length_pos]
  have lo := hs (along_mem.mpr ⟨le_rfl, s.length_pos.le⟩)
  have hi := hs (along_mem.mpr ⟨s.length_pos.le, le_rfl⟩)
  have m := hs (along_mem.mpr ⟨hm.1.le, hm.2.le⟩)
  cases hv : s.vertical
  · simp only [along, hv, Bool.false_eq_true, if_false, rim, boxSet, openBox,
      Set.mem_sdiff, Set.mem_prod] at lo hi m
    simp only [Bool.false_eq_true, if_false]
    by_contra outside
    have hl := lt_of_le_of_ne m.1.2.1 (Ne.symm fun eq => outside (Or.inl eq))
    have hh := lt_of_le_of_ne m.1.2.2 (fun eq => outside (Or.inr eq))
    exact m.2 ⟨⟨lo.1.1.1.trans_lt hm.1, hm.2.trans_le hi.1.1.2⟩, hl, hh⟩
  · simp only [along, hv, if_true, rim, boxSet, openBox,
      Set.mem_sdiff, Set.mem_prod] at lo hi m
    simp only [if_true]
    by_contra outside
    have hl := lt_of_le_of_ne m.1.1.1 (Ne.symm fun eq => outside (Or.inl eq))
    have hh := lt_of_le_of_ne m.1.1.2 (fun eq => outside (Or.inr eq))
    exact m.2 ⟨⟨hl, hh⟩, lo.1.2.1.trans_lt hm.1, hm.2.trans_le hi.1.2.2⟩

private theorem carries_at {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {s : Segment}
    {p : Point} {a : Option ℕ} (lab : carries B D E s a) (hp : p ∈ points s) :
    Carrier B D E p s.vertical a := by
  cases a with
  | none =>
    obtain ⟨x, _, rfl⟩ := on_rod hp
    have hb := rim_transverse lab
    cases hv : s.vertical <;> simp [Carrier, along, hv] at hb ⊢ <;> exact hb
  | some n =>
    obtain ⟨_, i, hi, label, line, sub⟩ := lab
    exact ⟨i, hi, line.1, label, sub hp⟩

private theorem edge_mem {I : Interval ℝ} (h : I.lo ≤ I.hi) (d : Bool) :
    edge I d ∈ Set.Icc I.lo I.hi := by
  cases d <;> simp [edge, h]

theorem corner_carriers {B R : Box ℝ} {D : Set Rod} {E : Set Stroke} {L : Labels}
    (t : Tile B (walls B D E) R) (lab : labelled B D E R t.size L) (d : Dir) :
    Carrier B D E (corner R d) false (horizontal L d) ∧
    Carrier B D E (corner R d) true (vertical L d) := by
  obtain ⟨dx, dy⟩ := d
  obtain ⟨south, east, north, west⟩ := lab
  constructor
  · cases dy
    · exact carries_at north ⟨edge_mem t.size.1.le dx, rfl⟩
    · exact carries_at south ⟨edge_mem t.size.1.le dx, rfl⟩
  · cases dx
    · exact carries_at east ⟨rfl, edge_mem t.size.2.le dy⟩
    · exact carries_at west ⟨rfl, edge_mem t.size.2.le dy⟩

private theorem rod_away_from_parallel_frame {B : Box ℝ} {D : Set Rod} {E : Set Stroke}
    {p : Point} {i : Rod} (h : Diagram B D) (hi : i ∈ D) (hp : p ∈ extended i E) :
    ¬ Carrier B D E p i.bar.vertical none := by
  have hb := h.inside i hi (along_mem.mpr ⟨le_rfl, i.bar.length_pos.le⟩)
  obtain ⟨x, rfl⟩ := extended_line hp
  cases hv : i.bar.vertical
  · simp only [along, hv, Bool.false_eq_true, if_false, Carrier] at hb ⊢
    rintro (eq | eq)
    · exact hb.2.1.ne eq.symm
    · exact hb.2.2.ne eq
  · simp only [along, hv, if_true, Carrier] at hb ⊢
    rintro (eq | eq)
    · exact hb.1.1.ne eq.symm
    · exact hb.1.2.ne eq

theorem carrier_unique {B : Box ℝ} {D : Set Rod} {E : Set Stroke} {p : Point} {v : Bool}
    {a b : Option ℕ} (h : Diagram B D) (ha : Carrier B D E p v a)
    (hb : Carrier B D E p v b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n =>
      obtain ⟨i, hi, rfl, _, hp⟩ := hb
      exact (rod_away_from_parallel_frame h hi hp ha).elim
  | some n =>
    obtain ⟨i, hi, rfl, rfl, hp⟩ := ha
    cases b with
    | none => exact (rod_away_from_parallel_frame h hi hp hb).elim
    | some m =>
      obtain ⟨j, hj, dir, rfl, hq⟩ := hb
      rw [one_direction h hi hj hp hq dir.symm]

end Lax610153Proofs
