import Lax610153Proofs.TestBands
import Lax610153Proofs.ClockBand
import Lax610153Proofs.StripCount

open scoped BigOperators

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.Bands Lax610153.Strips Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Availability Lax610153.Orientation

/-- Refining by all row time intervals gives bands on which every
version uses one fixed row, possibly viewed on the other copy. -/
theorem row_overlay {B : Cell} {T : Source B} {m s : ℕ} (r : Record T m s)
    (V : Fin m → Set Strip) (P : Systems m)
    (til : ∀ v, Tiling (states r) (P v) (V v)) :
    ∃ G, Split (states r) G ∧
      G.ncard ≤ 24 * (∑ v, (locations (V v)).ncard) + 6 * T.U.ncard ∧
      ∀ I ∈ G, ∀ x ∈ I, ∀ y ∈ I, ∀ v, ∃ u ∈ V v, ∃ i ≤ u.len,
        (x ∈ row u i ∧ y ∈ row u i) ∨ (other x ∈ row u i ∧ other y ∈ row u i) := by
  classical
  let F : Set (Fin m × Strip × ℕ) := {e | e.2 ∈ locations (V e.1)}
  let tag (v : Fin m) := (fun p : Strip × ℕ => (v, p)) '' locations (V v)
  have union : F = ⋃ v ∈ (Finset.univ : Finset (Fin m)), tag v := by
    ext ⟨v, p⟩
    simp [F, tag]
  have finite : F.Finite := by
    rw [union]
    exact (Finset.univ : Finset (Fin m)).finite_toSet.biUnion
      (fun v _ => (til v).countable.image _)
  have tagCount (v : Fin m) : (tag v).ncard = (locations (V v)).ncard :=
    Set.ncard_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)
  have count : F.ncard ≤ ∑ v, (locations (V v)).ncard := by
    rw [union]
    simpa only [tagCount] using (Finset.univ : Finset (Fin m)).set_ncard_biUnion_le tag
  have rowBand (e : Fin m × Strip × ℕ) (he : e ∈ F) : Band (row e.2.1 e.2.2) :=
    ((til e.1).valid e.2.1 he.1).interval e.2.2 he.2
  let anchor (e : Fin m × Strip × ℕ) : Tick :=
    if h : e ∈ F then (rowBand e h).nonempty.choose else ((∅, 0), false)
  let panel (e : Fin m × Strip × ℕ) := (anchor e).1.1
  let span (e : Fin m × Strip × ℕ) := time '' row e.2.1 e.2.2
  have anchorRow {e : Fin m × Strip × ℕ} (he : e ∈ F) : anchor e ∈ row e.2.1 e.2.2 := by
    dsimp only [anchor]
    rw [dif_pos he]
    exact (rowBand e he).nonempty.choose_spec
  have spans : ∀ e ∈ F, (span e).Nonempty ∧ (span e).OrdConnected ∧
      span e ⊆ Set.Icc (r.R.lo (panel e)) (r.R.hi (panel e)) := by
    intro e he
    have band := rowBand e he
    refine ⟨band.nonempty.image time, time_band band, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have eq := (band.fixed z hz (anchor e) (anchorRow he)).1
    have hzState := (til e.1).inside e.2.1 he.1 e.2.2 he.2 hz
    change z.1.1 = panel e at eq
    rw [← eq]
    exact hzState.2
  obtain ⟨G, split, small, test⟩ := test_bands r F finite panel span spans
  refine ⟨G, split, small.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 count) _), ?_⟩
  intro I hI x hx y hy v
  have same := (split.band I hI).fixed x hx y hy
  have inState : x ∈ states r := by
    rw [← split.union]
    exact Set.mem_sUnion.mpr ⟨I, hI, hx⟩
  have flip : ∀ z ∈ states r, other z ∈ states r := fun _ hz => hz
  obtain ⟨p, ⟨hp, rowX⟩, _⟩ := locate_unique (til v) flip x inState
  let e : Fin m × Strip × ℕ := (v, p)
  have he : e ∈ F := hp
  have band := rowBand e he
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  rcases rowX with onCopy | onOther
  · have eqPanel : x.1.1 = panel e := (band.fixed x onCopy (anchor e) (anchorRow he)).1
    have yTime := (test I hI x hx y hy e he eqPanel).mp (Set.mem_image_of_mem time onCopy)
    exact Or.inl ⟨onCopy, from_time band onCopy same yTime⟩
  · have eqPanel : x.1.1 = panel e := (band.fixed (other x) onOther (anchor e) (anchorRow he)).1
    have xTime : time (other x) ∈ span e := Set.mem_image_of_mem time onOther
    have yTime := (test I hI x hx y hy e he eqPanel).mp xTime
    have otherSame : sameCopy (other x) (other y) := ⟨same.1, congrArg Bool.not same.2⟩
    exact Or.inr ⟨onOther, from_time band onOther otherSame yTime⟩

end Lax610153Proofs
