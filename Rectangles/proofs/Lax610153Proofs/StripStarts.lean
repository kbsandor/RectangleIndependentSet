import Lax610153Proofs.ForwardWindows
import Lax610153Proofs.NoOverlap
import Lax610153Proofs.PathExtension
import Lax610153Proofs.StripCount

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Copies
open scoped Classical
variable {P Q E : Lax610153.Walks.System} {n k i j : ℕ} {a b : ℕ → Tick} {x y : Tick}
open Lax610153.Bands
variable {D I J : Set Tick} {F G : Set (Set Tick)} {f g : Tick → Tick}
open Lax610153.Strips Lax610153.ItineraryWindows Lax610153.Schedules Lax610153.Predecessor
open Lax610153.Versions (Record)
variable {B : Cell} {A : Source B} {m s : ℕ}

/-- Complete the directed path and orient its entire spelling.
The resulting route starts on the same panel domain, even for
an isolated row. -/
theorem oriented_through (p : Paired P) (h : Charts D P F)
    (sep : ∀ x y, P x y → ¬sameCopy x y) (few : short P k) (hx : x ∈ D) :
    ∃ z ∈ D, ∃ n ≤ k, complete P n (route P z) ∧ chosen n (route P z) ∧
      ∃ i ≤ n, (route P z i).1 = x.1 := by
  obtain ⟨l,a,c,i,le,eq⟩ := complete_through p few x
  have build {b : ℕ → Tick} {j : ℕ} (t : complete P l b) (o : chosen l b)
      (lj : j ≤ l) (pos : b j = x ∨ b j = other x) :
      ∃ z ∈ D, ∃ n ≤ k, complete P n (route P z) ∧ chosen n (route P z) ∧
        ∃ i ≤ n, (route P z i).1 = x.1 := by
    have start : b 0 ∈ D := by
      by_cases plus : 0 < l
      · exact h.stays _ _ (t.1 0 plus)
      obtain rfl : j = 0 := by omega
      rcases pos with e|e
      · rwa [e]
      · rw [e]
        exact h.flip _ hx
    have same := route_at p t.1
    have spells : ∀ i ≤ l, sameCopy (route P (b 0) i) (b i) :=
      fun i lt => by rw [same i lt]; exact ⟨rfl,rfl⟩
    refine ⟨b 0,start,l,few _ _ t.1,⟨?_,t.2.1,?_⟩,(chosen_congr spells).mpr o,j,lj,?_⟩
    · intro r lr
      rw [same _ lr.le,same _ lr]
      exact t.1 _ lr
    · rw [same _ le_rfl]
      exact t.2.2
    rw [same _ lj]
    rcases pos with e|e
    · rw [e]
    · rw [e]; rfl
  rcases choose_orientation p sep c with o|o
  · exact build c o le (Or.inl eq)
  apply build (reverse_complete p c) o (Nat.sub_le l i)
  right
  rw [flipPath,Nat.sub_sub_self le,eq]

theorem make_path (h : Charts D P F) (q : Split D G) (w : Windows P F k G)
    (hi : I ∈ G) (hx : x ∈ I) (le : n ≤ k) (cx : complete P n (route P x))
    (o : chosen n (route P x)) : Path P ⟨I,n,route P⟩ := by
  refine ⟨fun _ _ => rfl,fun _ hy => window_complete h w hi hx hy le cx,?_,?_,?_⟩
  · intro y hy
    exact (chosen_congr (a := route P x) (b := route P y)
      (fun i lt => (w.maps I hi i (lt.trans le)).fixed _ hx _ hy)).mp o
  · exact fun _ lt => window_row q w hi (lt.trans le)
  · exact fun i lt => (w.maps _ hi i (lt.trans le)).read

theorem path_starts (p : Paired P) (q : Split D G)
    (u v : Strip) (hu : u.start ∈ G) (hv : v.start ∈ G)
    (a : Path P u) (b : Path P v) (eu : u.route = route P) (ev : v.route = route P)
    (hx : x ∈ u.start) (hy : x ∈ v.start) : u = v := by
  have same : u.start = v.start := by
    by_contra ne
    exact Set.disjoint_left.mp (q.apart hu hv ne) hx hy
  have len := (path_unique p (a.trace _ hx) (b.trace _ hy)
    (Nat.zero_le _) (Nat.zero_le _) ((a.beginAt _ hx).trans (b.beginAt _ hy).symm)).2.1
  cases u
  cases v
  simp only at same len eu ev
  congr 1
  exact eu.trans ev.symm

end Lax610153Proofs
