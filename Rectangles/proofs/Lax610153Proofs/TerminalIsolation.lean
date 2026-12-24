import Lax610153Proofs.TerminalOrder
import Lax610153Proofs.CorrectedIsolation
import Lax610153Proofs.RegularClip
import Lax610153Proofs.InitialSlab

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Spines Lax610153.Slabs Lax610153.Levels Lax610153.Overlay
open Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (base Record)
variable {ι : Type} {B : Cell} {S : ι → Segment} {m s d G : ℕ}
variable {k l : Level S B m s} {H : Memory} {D : Stage ι s}
variable {X Y : Sheet m s} {F : Finset Segment} {v : Fin m} {i j : Index s}
variable {P T : Region}

open Lax610153.Extensions Lax610153.SegmentTrees Lax610153.RowAccounting Lax610153.Strips
variable {V : Finset ι}

/-- The width obtained by counting the clipping, the actual correcting
boxes and the final peeled differences separately. -/
def terminalWidth (p n d : ℕ) : ℕ :=
  192*(p + 2*(2*(p + 32*n^2)^2 + 8*((10+168*(d+2))*n))^2 + 1)^2

/-- Lines 934–961. A single terminal entry, including its actual
assigned and free segments, admits an isolation tree without further loss. -/
theorem terminal_isolation (hs : 0 < s) (h : presents k.book X) (hi : i ∈ members X v)
    (price : limits S k.q.free k.A d) (reg : IsRegion P) (sub : P ⊆ zone k.A i)
    (input : Free S V B) (inside : ∀ a ∈ V, points (S a) ⊆ interior P)
    (classified : ∀ a ∈ V, (∃ b ∈ k.q.free, S b = S a) ∨
      (∃ j, protectedAt k.book X v j ∧ j.bar = S a)) :
    isolates S V P (terminalWidth (sides P) ((s+1)*(base s)^m) d) := by
  let U := portion k.A i
  let R (t : ℝ) := closure (interior (P ∩ U t))
  have mono {t u : ℝ} (smaller : U t ⊆ U u) : R t ⊆ R u :=
    closure_mono (interior_mono (Set.inter_subset_inter_right _ smaller))
  have inc (t : ℝ) : R t ⊆ P ∩ U t :=
    closure_minimal interior_subset ((region_isClosed reg).inter
      (region_isClosed ((whole_geometry hs h hi).2.2.2.1 t).1))
  obtain ⟨t,T,mem,chain,separate,bad⟩ := terminal_order hs h hi price sub input inside classified
  refine isolation_from_order input reg inside (fun a => R (t a)) T ?_ mem ?_ separate ?_
  · intro a ha
    obtain ⟨ok,cost⟩ := (whole_geometry hs h hi).2.2.2.1 (t a)
    exact ⟨clip_region reg ok,(inc (t a)).trans Set.inter_subset_left,
      (clip_sides reg ok).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_left cost _) 2))⟩
  · intro a ha b hb
    exact (chain a ha b hb).imp (fun h => ⟨h.1,mono h.2⟩) (fun h => ⟨h.1,mono h.2⟩)
  intro a ha
  obtain ⟨E,num,test⟩ := bad a ha
  refine ⟨E,num,?_⟩
  intro b hb free
  obtain ⟨yes,no⟩ := test b hb free
  constructor
  · intro before
    unfold R U
    rw [clip_interior reg ((whole_geometry hs h hi).2.2.2.1 (t a)).1]
    exact Set.subset_inter (inside b hb) (yes before)
  exact fun after => (no after).mono_right ((inc (t a)).trans Set.inter_subset_right)

/-- A one-level history needs no strip-boundary charge, even if there
are no selected dyadic stops. -/
theorem single_level_isolation (hs : 0 < s) (h : presents k.book X)
    (single : (X.layers v).rings = ∅ ∧ (locations (X.paths v)).ncard = 1)
    (price : limits S k.q.free k.A d) :
    isolates S k.q.free (boxSet B) (terminalWidth (sides (boxSet B)) ((s+1)*(base s)^m) d) := by
  obtain ⟨i,mem,frame⟩ := initial_frame_strip hs h single
  have hi : i ∈ members X v := by simp [mem]
  have reg := (whole_geometry hs h hi).1
  rw [frame] at reg
  refine terminal_isolation hs h hi price reg frame.ge k.recorded.valid.input ?_
    (fun a ha => Or.inl ⟨a,ha,rfl⟩)
  intro a ha
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  exact k.recorded.valid.input.inside a ha

end Lax610153Proofs
