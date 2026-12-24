import Lax610153Proofs.NearestReturn
import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.BlockTrimming
import Lax610153Proofs.ReturnRemainder

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies
open scoped Classical
variable {P Q E : Lax610153.Walks.System} {n k i j : ℕ} {a b : ℕ → Tick} {x y : Tick}
open Lax610153.Bands
variable {D I J : Set Tick} {G : Set (Set Tick)} {f g : Tick → Tick}
open Lax610153.Strips Lax610153.ItineraryWindows Lax610153.Schedules Lax610153.Predecessor
open Lax610153.Versions (Record)
variable {B : Cell} {A : Source B} {m s : ℕ}

open Lax610153.Readings Lax610153.Traversals Lax610153.WindowTests Lax610153.ReturnTests
open Lax610153.Returns Lax610153.Trimming Lax610153.Availability Lax610153.Deletions
variable {F : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {α : Type} {e d : Edge}

theorem key_same (eq : spelling n a = spelling n b) (i : ℕ) (le : i ≤ n) :
    sameCopy (a i) (b i) := by
  have h := congrFun eq ⟨i,Nat.lt_succ_of_le le⟩
  have l := congrArg Prod.fst h
  have r := congrArg Prod.snd h
  exact ⟨l,r⟩

/-- No extra return witness is needed. The whole panel itinerary
serves as key for an extension and a numbering of its components. -/
theorem sample_valid (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (go : journey P n (afterEdge e) (afterEdge d))
    (back : sameCopy (afterEdge e) (afterEdge d)) :
    let u := sample P n e
    realizes P n (spelling n (route P (afterEdge e))) u.1 u.2 ∧
      u.1 (time (afterEdge e)) = time (afterEdge d) := by
  obtain ⟨a,h,first,last⟩ := journey_run go
  have same (i) (hi : i ≤ n) : route P (afterEdge e) i = a i := by
    rw [← first]
    exact route_at p h i hi
  have start : sameCopy (a 0) (a n) := by rwa [first,last]
  have incl {a} (q : follows P n a) : follows r.P n a := fun i hi => sub _ _ (q i hi)
  obtain ⟨f,pl,read⟩ := return_extension r n a (incl h) start
  obtain ⟨num,count⟩ := return_numbering f
  have eq : spelling n a = spelling n (route P (afterEdge e)) := by
    funext i
    simp only [spelling,same _ (Nat.le_of_lt_succ i.isLt)]
  have ex : ∃ u : (ℝ ≃o ℝ) × (ℝ → ℤ),
      realizes P n (spelling n (route P (afterEdge e))) u.1 u.2 :=
    ⟨(f,num),pl,count,fun b run key => read b (incl run) (key_same (eq.trans key.symm))⟩
  dsimp only [sample]
  rw [phase,dif_pos ex]
  have e' := ex.choose_spec.2.2 a h eq
  rw [first,last] at e'
  exact ⟨ex.choose_spec,e'⟩

/-- Two copies of the same period use identical block boundaries. -/
theorem common_sample {e' : Edge}
    (agree : ∀ i ≤ n, sameCopy (route P (afterEdge e) i) (route P (afterEdge e') i)) :
    sample P n e = sample P n e' := by
  have key : spelling n (route P (afterEdge e)) = spelling n (route P (afterEdge e')) := by
    funext i
    have t := agree i.val (Nat.le_of_lt_succ i.isLt)
    exact Prod.ext t.1 t.2
  rw [sample,sample,key]

variable [Fintype α] {v : Fin m} {name : Fin m → Edge → α}
variable {c : Lax610153.Deletions.Choice m s (Alphabet s α)}

theorem actual_crossing (r : Record A m s) (v : Fin m) (name : Fin m → Edge → α)
    (c : Lax610153.Deletions.Choice m s (Alphabet s α))
    (p : Paired (prior F E U w v)) (q : Paired (newly E w v))
    (sub : ∀ x y, prior F E U w v x y → r.P x y)
    (hit : nearest (prior F E U w v) (newly E w v) s (name v) d n e) :
    let u := sample (prior F E U w v) n e
    let t := time (afterEdge e)
    crossing (actualTests s F E U w name) c v d.1 d.2 ↔
      time (afterEdge d) ∉ block u.1 u.2 s (c.shift v) t := by
  intro u t
  obtain ⟨valid,eq⟩ := sample_valid r p sub hit.1.2.2.2.2.2 hit.1.2.2.2.1
  change u.1 t = _ at eq
  rw [← eq]
  have key := test_index_eq p q hit
  change testIndex _ _ _ _ _ = if u.1 t = t then _ else some (u.2 t) at key
  simp only [crossing,actualTests,checked,key]
  by_cases fixed : u.1 t = t
  · simp [fixed,block]
  simp only [if_neg fixed,Option.isSome_some,Option.getD_some,true_and]
  exact (leaves_block valid.2.1 (c.shift v) fixed).symm

end Lax610153Proofs
