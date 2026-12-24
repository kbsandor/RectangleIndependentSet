import Lax610153.Levels
import Lax610153Proofs.FitCuts
import Lax610153Proofs.SpineResults

/-!
# Free-contact bounds at the initial height sweep and every stopped level
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.Extensions Lax610153.Panels Lax610153.Combs
open Lax610153.Predecessor Lax610153.Provisional Lax610153.Versions
open Lax610153.Levels Lax610153.Groups

/-- Above the number of free segments neither direction can insert a comb. -/
theorem stopped_of_card_lt {ι : Type} [DecidableEq ι] {S : ι → Segment}
    {B : Cell} {q : State ι} {g : Rules ι} {d : ℕ} (lt : q.free.card < d) :
    Stopped S B g d q := by
  classical
  have few (T : ι → Segment) (a b y : ℝ) :
      (crossings T q.free a b y).card < d :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt lt
  rintro q' (⟨a, b, y, _, many, _⟩ | ⟨a, b, y, _, many, _⟩)
  · exact (few S a b y).not_ge many
  · exact (few (turn ∘ S) a b y).not_ge many

/-- The initial height sweep inherits the free-contact bound from
stopping. The frame frontier meets no free segment. -/
theorem initial_contacts {B : Cell} {A : Source B} {m s d : ℕ} {r : Record A m s}
    {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι} {g : Rules ι}
    (initial : Initial A r) (rec : Recorded S B q A.D) (hd : 0 < d)
    (stop : Stopped S B g d q) :
    (∀ C ∈ A.U, ∀ t : Segment, points t ⊆ frontier (area C) →
      (contacts S q.free t).card ≤ 18 * (d + 2)) ∧
    (∀ C ∈ A.U, ∀ t, CutBound S q.free d ((A.m C).cutAt t)) := by
  classical
  have clear : q.combs = ∅ := by
    simpa [initial.rods, drawing] using rec.exactUnion.symm
  have frame : area ({B} : Set Cell) = boxSet B := by
    ext p
    simp [area]
  have inner : interior (boxSet B) = openBox B := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    rfl
  constructor
  · intro C hc t side
    have eq : C = {B} := Set.mem_singleton_iff.mp (initial.panel ▸ hc)
    rw [eq, frame] at side
    have no : contacts S q.free t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨free, p, onSide, onSeg⟩ := Finset.mem_filter.mp hi
      have front := side onSide
      rw [frontier, inner] at front
      exact front.2 (rec.valid.input.inside i free onSeg)
    simp [no]
  · intro C hc t
    obtain ⟨G, count, cover⟩ := (motion_cuts (A.valid C hc) t).1
    refine ⟨G, count, cover, ?_⟩
    have each (e : Segment) : (contacts S q.free e).card ≤ d + 2 :=
      after_threshold rec.valid hd stop e (by simp [clear])
    calc
      _ ≤ ∑ _e ∈ G, (d + 2) := Finset.sum_le_sum fun e _ => each e
      _ = G.card * (d + 2) := Finset.sum_const_nat fun _ _ => rfl
      _ ≤ 2 * (d + 2) := Nat.mul_le_mul_right _ count
      _ ≤ 12 * (d + 2) := Nat.mul_le_mul_right _ (by decide)

/-- Every retained level has the same contact bounds, including an
empty stage kept by the restart procedure. -/
theorem advance_contacts {ι α : Type} [DecidableEq ι] [LinearOrder α]
    {S : ι → Segment} {B : Cell} {m s d : ℕ} {g : Rules ι}
    {policy : Policy S B m s α} {h k : Level S B m s}
    (advance : Advance g policy h d k) (hd : 0 < d) :
    (∀ C ∈ k.A.U, ∀ t : Segment, points t ⊆ frontier (area C) →
      (contacts S k.q.free t).card ≤ 18 * (d + 2)) ∧
    (∀ C ∈ k.A.U, ∀ t, CutBound S k.q.free d ((k.A.m C).cutAt t)) := by
  rcases advance.result with ⟨rfl, start⟩ | ⟨N, G, H, J, L, step, _, _⟩
  · exact initial_contacts start h.recorded hd advance.stop
  · exact ⟨step.sidesFree, step.cutsFree⟩

end Lax610153Proofs
