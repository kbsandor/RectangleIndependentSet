import Lax610153Proofs.MoveStrips
import Lax610153Proofs.FreshDomain
import Lax610153Proofs.ScoreOverlay
import Lax610153Proofs.DecisionBands
import Lax610153Proofs.ProjectedLength
import Lax610153Proofs.OldSubwalk
import Lax610153Proofs.SymbolBands

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies Lax610153.Bands Lax610153.Predecessor
open Lax610153.Traversals Lax610153.Readings Lax610153.WindowTests Lax610153.CodedLevels
open Lax610153.ReturnTests Lax610153.StripPolicy Lax610153.Availability Lax610153.Deletions
open Lax610153.Strips Lax610153.BandMaps Lax610153.Refinement
open Lax610153.Spines Lax610153.Combs Lax610153.Extensions Lax610153.Transfer Lax610153.Subdivision
open Lax610153.Update Lax610153.Required Lax610153.Levels Lax610153.Versions
open scoped Classical

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s N k : ℕ}
variable {P F E : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {A T : Source B} {L : Layout B} {G : Lax610153.Children.Family A L}
variable {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
variable {α : Type} [Fintype α] {q t : State ι} {d : ℕ}

variable [DecidableEq ι] {r : Record A m s} {u : Record T m s} {v : Fin m}

open Lax610153.ItineraryWindows
variable [LinearOrder α] {choose : Lax610153.Versions.Windows m s α}

theorem chart_by_cost (r : Record A m s) (sub : ∀ x y, P x y → r.P x y)
    {z : ℕ} (cost : domainCost P z) :
    ∃ Y, Charts (states r) P Y ∧ Y.ncard ≤ 24*(z+2*r.D.ncard)+6*A.U.ncard := by
  obtain ⟨F, finite, size, band, cover⟩ := cost
  have source (I : Set Tick) (hI : I ∈ F) : I ⊆ states r := by
    intro x hx
    have member : x ∈ dom P := cover ▸ Set.mem_sUnion_of_mem hx hI
    obtain ⟨y, xy⟩ := member
    exact pair_inside r x y (sub x y xy)
  obtain ⟨G, charts, count⟩ := domain_charts r sub F finite
    (fun I hI => ⟨band I hI, source I hI⟩) (fun x => by rw [cover]; rfl)
  exact ⟨G,charts,by omega⟩

theorem omitted_domains (u : Record T m s) {W : Set (Set Tick)} {z : ℕ}
    (p : Paired (fun x y => E x y ∨ E y x))
    (sub : ∀ x y, E x y ∨ E y x → u.P x y)
    (cost : domainCost (fun x y => E x y ∨ E y x) z)
    (g : Split (states u) W)
    (same : ∀ x y, constantOn W x y → w x = w y ∧ w (other x) = w (other y)) (v : Fin m) :
    domainCost (newly E w v) (2*(24*(z+2*u.D.ncard)+6*T.U.ncard+W.ncard)) := by
  obtain ⟨Y, chart, size⟩ := chart_by_cost u sub cost
  let ok (x y : Tick) := w (other x) ≠ v ∧ w (other y) ≠ v
  have eq : newly E w v = fun x y => (E x y ∨ E y x) ∧ ok x y := by
    funext x y
    apply propext
    unfold newly kept ok
    tauto
  rw [eq]
  have rule (x y a b : Tick) (_ : E x a ∨ E a x) (_ : E y b ∨ E b y)
      (hx : constantOn W x y) (ha : constantOn W (other a) (other b)) : ok x a ↔ ok y b := by
    unfold ok
    rw [(same _ _ hx).2,(same _ _ ha).1]
  obtain ⟨Z,fin,le,rest⟩ := decision_bands u p sub chart g rule
  exact ⟨Z,fin,by omega,rest⟩

theorem prior_domains {a b : ℕ} (left : domainCost (moved F (U v)) a)
    (right : domainCost (newly E w v) b) : domainCost (prior F E U w v) (a+b) := by
  obtain ⟨X,hx,lx,bx,dx⟩ := left
  obtain ⟨Y,hy,ly,by',dy⟩ := right
  refine ⟨X ∪ Y,hx.union hy,(Set.ncard_union_le X Y).trans (Nat.add_le_add lx ly),
    fun I h => h.elim (bx I) (by' I),?_⟩
  rw [Set.sUnion_union,dx,dy]
  ext x
  change (∃ y, moved F (U v) x y) ∨ (∃ y, newly E w v x y) ↔
    ∃ y, moved F (U v) x y ∨ newly E w v x y
  exact (exists_or).symm

theorem prior_symbol_bound (u : Record T m s) (p : Paired P) (sub : ∀ x y, P x y → u.P x y)
    {z : ℕ} (cost : domainCost P z) (room : 96*u.D.ncard + 6*T.U.ncard ≤ N) (k : ℕ) :
    let f := symbol P (paint (states u) u.P N) k
    ∃ Y, Split (states u) Y ∧
      Y.ncard ≤ 2*(k+2)*(24*(z+2*u.D.ncard)+6*T.U.ncard+2*(96*u.D.ncard+6*T.U.ncard)) ∧
      ∀ I ∈ Y, ∀ x ∈ I, ∀ y ∈ I, ∀ a b, P x a → P y b → f (x,a) = f (y,b) := by
  obtain ⟨X,hx,nx⟩ := chart_by_cost u sub cost
  obtain ⟨Y,hy,ny,c⟩ := paired_color_chart hx (paint_local u room)
  obtain ⟨Z,hz,nz,t⟩ := symbol_bands u p sub hy (paint (states u) u.P N)
    (fun x y h => (c x y h).1) (fun x y h => (c x y h).2) k
  exact ⟨Z,hz,nz.trans (Nat.mul_le_mul_left _ (by omega)),t⟩

end Lax610153Proofs
