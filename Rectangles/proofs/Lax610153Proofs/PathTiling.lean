import Lax610153Proofs.StripStarts
import Lax610153Proofs.DomainCharts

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

/-- Lines 518–526. Select the start intervals with the chosen
complete orientation. Every position has exactly one strip and
one row, including isolated points and isolated rows. -/
theorem strips_from_windows (p : Paired P) (h : Charts D P F)
    (sep : ∀ x y, P x y → ¬sameCopy x y) (few : short P k)
    (q : Split D G) (w : Windows P F k G) :
    ∃ U, Tiling D P U ∧ U.ncard ≤ G.ncard ∧ (∀ u ∈ U, u.len ≤ k) ∧
      (locations U).ncard ≤ (k+1) * G.ncard := by
  let U := {u : Strip | u.start ∈ G ∧ u.route = route P ∧ Path P u}
  have valid (u) (hu : u ∈ U) : Path P u := hu.2.2
  have starts (u) (hu : u ∈ U) (v) (hv : v ∈ U) (x) (hx : x ∈ u.start) (hy : x ∈ v.start) :
      u = v := path_starts p q u v hu.1 hv.1 hu.2.2 hv.2.2 hu.2.1 hv.2.1 hx hy
  have inj : Set.InjOn Strip.start U := by
    intro u hu v hv eq
    obtain ⟨x,hx⟩ := (q.band _ hu.1).nonempty
    exact starts _ hu _ hv x hx (eq ▸ hx)
  have maps : Set.MapsTo Strip.start U G := fun _ hu => hu.1
  have finite := q.finite.of_injOn maps inj
  have count := Set.ncard_le_ncard_of_injOn Strip.start (fun _ hu => maps hu) inj q.finite
  have bound (u) (hu : u ∈ U) : u.len ≤ k := by
    obtain ⟨x,hx⟩ := (q.band _ hu.1).nonempty
    exact few _ _ ((valid u hu).trace x hx).1
  obtain ⟨fin,size⟩ := strip_count finite bound
  refine ⟨U,⟨finite,valid,?_,?_,fin⟩,count,bound,size.trans (Nat.mul_le_mul_left _ count)⟩
  · rintro u hu i le _ ⟨x,hx,rfl⟩
    obtain ⟨J,hj,act⟩ := w.tests u.start hu.1 _ (le.trans (bound _ hu))
    rw [hu.2.1,← h.union]
    exact Set.mem_sUnion.mpr ⟨J,hj,act x hx⟩
  intro z hz
  obtain ⟨x,hx,n,le,c,o,i,hi,pos⟩ := oriented_through p h sep few hz
  rw [← q.union] at hx
  obtain ⟨I,hI,mem⟩ := Set.mem_sUnion.mp hx
  let u : Strip := ⟨I,n,route P⟩
  have hu : u ∈ U := ⟨hI,rfl,make_path h q w hI mem le c o⟩
  have atZ : lies u i z := ⟨x,mem,pos⟩
  refine ⟨(u,i),⟨⟨hu,hi⟩,atZ⟩,?_⟩
  rintro ⟨v,j⟩ ⟨⟨hv,hj⟩,atZ'⟩
  exact Prod.ext (strip_no_overlap p valid starts hv hu hj hi atZ' atZ).1
    (strip_no_overlap p valid starts hv hu hj hi atZ' atZ).2

theorem path_tiling (r : Record A m s) (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (h : Charts (states r) P F) (few : short P k) :
    ∃ U, Tiling (states r) P U ∧ (∀ u ∈ U, u.len ≤ k) ∧
      (locations U).ncard ≤ (k+1)^2 * F.ncard := by
  obtain ⟨G,q,cost,w⟩ := forward_windows r p sub h k
  obtain ⟨U,t,_,le,num⟩ :=
    strips_from_windows p h (fun x y xy => arc_separate r x y (sub _ _ xy)) few q w
  refine ⟨U,t,le,num.trans ?_⟩
  rw [pow_two,mul_assoc]
  exact Nat.mul_le_mul_left _ cost

/-- In particular the actual common pairing needs no input of
named intervals. Its physical table provides every initial cut. -/
theorem common_strips (r : Record A m s) (few : short r.P k) :
    ∃ U, Tiling (states r) r.P U ∧ (∀ u ∈ U, u.len ≤ k) ∧
      (locations U).ncard ≤ (k+1)^2 * (96 * r.D.ncard + 6 * A.U.ncard) := by
  obtain ⟨F,h,cost⟩ := common_charts r
  obtain ⟨U,t,le,num⟩ := path_tiling r r.pairs (fun _ _ h => h) h few
  exact ⟨U,t,le,num.trans (Nat.mul_le_mul_left _ cost)⟩

end Lax610153Proofs
