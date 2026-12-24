import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Sectors Lax610153.Patterns
open Lax610153.Shapes Lax610153.Groups Lax610153.Regions Lax610153.Panels

private def pullInterval (o : ℝ) (a : Bool) (l r : ℝ) : Interval ℝ :=
  if a then ⟨o + l, o + r⟩ else ⟨o - r, o - l⟩

private theorem pull_length {l r : ℝ} (o : ℝ) (a : Bool) (lt : l < r) :
    (pullInterval o a l r).lo < (pullInterval o a l r).hi := by
  cases a <;> simp [pullInterval] <;> linarith

private theorem pull_closed (o x l r : ℝ) (a : Bool) :
    x ∈ Set.Icc (pullInterval o a l r).lo (pullInterval o a l r).hi ↔
      rel o a x ∈ Set.Icc l r := by
  cases a <;> simp only [pullInterval, rel, Set.mem_Icc, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem pull_open (o x l r : ℝ) (a : Bool) :
    x ∈ Set.Ioo (pullInterval o a l r).lo (pullInterval o a l r).hi ↔
      rel o a x ∈ Set.Ioo l r := by
  cases a <;> simp only [pullInterval, rel, Set.mem_Ioo, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

private def pullBox (o : Point) (a : Dir) (l r : Point) : Cell :=
  ⟨pullInterval o.1 a.1 l.1 r.1, pullInterval o.2 a.2 l.2 r.2⟩

private theorem pull_box_proper (o : Point) (a : Dir) {l r : Point}
    (x : l.1 < r.1) (y : l.2 < r.2) : proper (pullBox o a l r) :=
  ⟨pull_length o.1 a.1 x, pull_length o.2 a.2 y⟩

private theorem pull_box_closed (o l r z : Point) (a : Dir) :
    z ∈ boxSet (pullBox o a l r) ↔
      (chart o a z).1 ∈ Set.Icc l.1 r.1 ∧ (chart o a z).2 ∈ Set.Icc l.2 r.2 :=
  (pull_closed o.1 z.1 l.1 r.1 a.1).and (pull_closed o.2 z.2 l.2 r.2 a.2)

private theorem pull_box_open (o l r z : Point) (a : Dir) :
    z ∈ interior (boxSet (pullBox o a l r)) ↔
      (chart o a z).1 ∈ Set.Ioo l.1 r.1 ∧ (chart o a z).2 ∈ Set.Ioo l.2 r.2 := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  exact (pull_open o.1 z.1 l.1 r.1 a.1).and (pull_open o.2 z.2 l.2 r.2 a.2)

/-- A closed sweep band is the union of at most two physical rectangles
with disjoint interiors. A coordinate of zero growth contributes no rectangle. -/
theorem band_boxes {o l r : Point} {a : Dir} (le : l ≤ r) (pos : 0 < l.1 ∧ 0 < l.2) :
    ∃ F : Set Cell, F.Finite ∧ F.ncard ≤ 2 ∧ (∀ Q ∈ F, proper Q) ∧
      F.PairwiseDisjoint (fun Q => interior (boxSet Q)) ∧ area F = chart o a ⁻¹' band l r := by
  change l.1 ≤ r.1 ∧ l.2 ≤ r.2 at le
  let box (v : Bool) := if v then pullBox o a (l.1, 0) r else pullBox o a (0, l.2) (l.1, r.2)
  let G : Set Bool := {v | if v then l.1 < r.1 else l.2 < r.2}
  let F := box '' G
  have finite : G.Finite := Set.toFinite _
  have count : F.ncard ≤ 2 := by
    calc
      F.ncard ≤ G.ncard := Set.ncard_image_le finite
      _ ≤ (Set.univ : Set Bool).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = 2 := by simp
  have memX (z : Point) : z ∈ boxSet (box true) ↔
      (chart o a z).1 ∈ Set.Icc l.1 r.1 ∧ (chart o a z).2 ∈ Set.Icc 0 r.2 :=
    pull_box_closed o (l.1, 0) r z a
  have memY (z : Point) : z ∈ boxSet (box false) ↔
      (chart o a z).1 ∈ Set.Icc 0 l.1 ∧ (chart o a z).2 ∈ Set.Icc l.2 r.2 :=
    pull_box_closed o (0, l.2) (l.1, r.2) z a
  have apart : Disjoint (interior (boxSet (box true))) (interior (boxSet (box false))) := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    have x := (pull_box_open o (l.1, 0) r z a).mp hz
    have y := (pull_box_open o (0, l.2) (l.1, r.2) z a).mp hw
    exact lt_asymm x.1.1 y.1.2
  refine ⟨F, finite.image _, count, ?_, ?_, ?_⟩
  · rintro Q ⟨v, hv, rfl⟩
    cases v
    · exact pull_box_proper o a (l := (0, l.2)) (r := (l.1, r.2)) pos.1 hv
    · exact pull_box_proper o a (l := (l.1, 0)) (r := r) hv (pos.2.trans_le le.2)
  · rintro R ⟨v, _, rfl⟩ S ⟨w, _, rfl⟩ ne
    cases v <;> cases w
    · exact (ne rfl).elim
    · exact apart.symm
    · exact apart
    · exact (ne rfl).elim
  · ext z
    simp only [area, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨Q, ⟨v, hv, rfl⟩, hz⟩
      cases v
      · obtain ⟨x, y⟩ := (memY z).mp hz
        exact ⟨x.1, pos.2.le.trans y.1, x.2.trans le.1, y.2, Or.inr ⟨hv, y.1⟩⟩
      · obtain ⟨x, y⟩ := (memX z).mp hz
        exact ⟨pos.1.le.trans x.1, y.1, x.2, y.2, Or.inl ⟨hv, x.1⟩⟩
    · rintro ⟨x0, y0, xr, yr, ⟨growX, xL⟩ | ⟨growY, yL⟩⟩
      · exact ⟨box true, ⟨true, growX, rfl⟩, (memX z).mpr ⟨⟨xL, xr⟩, y0, yr⟩⟩
      · by_cases across : l.1 < (chart o a z).1
        · exact ⟨box true, ⟨true, across.trans_le xr, rfl⟩,
            (memX z).mpr ⟨⟨across.le, xr⟩, y0, yr⟩⟩
        · exact ⟨box false, ⟨false, growY, rfl⟩,
            (memY z).mpr ⟨⟨x0, le_of_not_gt across⟩, yL, yr⟩⟩

/-- The entire rectangle swept out in one growing coordinate lies in the band. -/
theorem band_corridor {o l r : Point} {a : Dir} {v : Bool} (le : l ≤ r)
    (pos : 0 < l.1 ∧ 0 < l.2) (growth : coord l v < coord r v) :
    ∃ R : Cell, proper R ∧ boxSet R ⊆ chart o a ⁻¹' band l r ∧
      (∀ z, z ∈ boxSet R ↔
        coord (chart o a z) v ∈ Set.Icc (coord l v) (coord r v) ∧
          coord (chart o a z) (!v) ∈ Set.Icc 0 (coord r (!v))) := by
  change l.1 ≤ r.1 ∧ l.2 ≤ r.2 at le
  cases v
  · let Q := pullBox o a (0, l.2) r
    have mem (z : Point) : z ∈ boxSet Q ↔
        (chart o a z).1 ∈ Set.Icc 0 r.1 ∧ (chart o a z).2 ∈ Set.Icc l.2 r.2 :=
      pull_box_closed o (0, l.2) r z a
    refine ⟨Q, pull_box_proper o a (l := (0, l.2)) (r := r) (pos.1.trans_le le.1) growth, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, y⟩ := (mem z).mp hz
      exact ⟨x.1, pos.2.le.trans y.1, x.2, y.2, Or.inr ⟨growth, y.1⟩⟩
    · intro z
      rw [mem]
      exact and_comm
  · let Q := pullBox o a (l.1, 0) r
    have mem (z : Point) : z ∈ boxSet Q ↔
        (chart o a z).1 ∈ Set.Icc l.1 r.1 ∧ (chart o a z).2 ∈ Set.Icc 0 r.2 :=
      pull_box_closed o (l.1, 0) r z a
    refine ⟨Q,pull_box_proper o a (l := (l.1, 0)) (r := r) growth (pos.2.trans_le le.2), ?_, mem⟩
    intro z hz
    obtain ⟨x, y⟩ := (mem z).mp hz
    exact ⟨pos.1.le.trans x.1, y.1, x.2, y.2, Or.inl ⟨growth, x.1⟩⟩

end Lax610153Proofs
