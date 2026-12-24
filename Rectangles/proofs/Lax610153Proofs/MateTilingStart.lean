import Lax610153Proofs.PathTiling

namespace Lax610153Proofs.MateTiling

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths
open Lax610153.Strips Lax610153.Bands Lax610153.Orientation Lax610153.ItineraryWindows
open Lax610153Proofs
open scoped Classical

def startDomain (D : Set Tick) (P : System) : Set Tick :=
  {x ∈ D | stop P (other x)}

private theorem oriented_start_through {P : System} {D : Set Tick}
    (p : Paired P) (source : ∀ x y, P x y → x ∈ D)
    (flip : ∀ x ∈ D, other x ∈ D) (sep : ∀ x y, P x y → ¬sameCopy x y)
    {k : ℕ} (few : short P k) (z : Tick) (hz : z ∈ D) :
    ∃ x ∈ D, ∃ n, complete P n (route P x) ∧ chosen n (route P x) ∧
      ∃ i ≤ n, (route P x i).1 = z.1 := by
  obtain ⟨n,a,c,i,hi,atZ⟩ := complete_through p few z
  have build {b : ℕ → Tick} {j : ℕ} (trace : complete P n b)
      (direction : chosen n b) (hj : j ≤ n) (pos : (b j).1 = z.1)
      (mem : b j = z ∨ b j = other z) :
      ∃ x ∈ D, ∃ n, complete P n (route P x) ∧ chosen n (route P x) ∧
        ∃ i ≤ n, (route P x i).1 = z.1 := by
    have inD : b 0 ∈ D := by
      by_cases positive : 0 < n
      · exact source _ _ (trace.1 0 positive)
      have zero : j = 0 := by omega
      subst j
      rcases mem with h | h
      · rwa [h]
      · rw [h]
        exact flip _ hz
    have same := route_at p trace.1
    have chosenRoute := (chosen_congr (a := b) (b := route P (b 0)) fun j hj =>
      by rw [same j hj]; exact ⟨rfl,rfl⟩).mp direction
    refine ⟨b 0, inD, n, ⟨?_, ?_, ?_⟩, chosenRoute, j, hj, ?_⟩
    · intro l hl
      rw [same l hl.le, same (l+1) hl]
      exact trace.1 l hl
    · rw [same 0 (Nat.zero_le _)]
      exact trace.2.1
    · rw [same n le_rfl]
      exact trace.2.2
    · rw [same j hj]
      exact pos
  rcases choose_orientation p sep c with forward | reverse
  · exact build c forward hi (congrArg Prod.fst atZ) (Or.inl atZ)
  have pos : flipPath n a (n-i) = other z := by
    rw [flipPath, Nat.sub_sub_self hi, atZ]
  exact build (reverse_complete p c) reverse (Nat.sub_le _ _)
    ((congrArg Prod.fst pos).trans (show (other z).1 = z.1 from rfl)) (Or.inr pos)

/-- The size of the new tiling is bounded by the number of bands of
possible starts. The auxiliary finite walk bound does not enter the
estimate. -/
theorem tiling_from_start_bands {D : Set Tick} {P : System} {F : Set (Set Tick)}
    {k : ℕ} (p : Paired P) (sep : ∀ x y, P x y → ¬sameCopy x y) (few : short P k)
    (source : ∀ x y, P x y → x ∈ D) (flip : ∀ x ∈ D, other x ∈ D)
    (split : Split (startDomain D P) F)
    (spread : ∀ I ∈ F, ∀ x ∈ I, ∀ n,
      complete P n (route P x) → chosen n (route P x) → Path P ⟨I,n,route P⟩) :
    ∃ W : Set Strip, Tiling D P W ∧ W.ncard ≤ F.ncard := by
  let W := {u : Strip | u.start ∈ F ∧ u.route = route P ∧ Path P u}
  have valid (u : Strip) (hu : u ∈ W) : Path P u := hu.2.2
  have starts (u : Strip) (hu : u ∈ W) (v : Strip) (hv : v ∈ W)
      (x : Tick) (hx : x ∈ u.start) (hy : x ∈ v.start) : u = v :=
    path_starts p split u v hu.1 hv.1 hu.2.2 hv.2.2 hu.2.1 hv.2.1 hx hy
  have injective : Set.InjOn Strip.start W := by
    intro u hu v hv eq
    obtain ⟨x, hx⟩ := (split.band u.start hu.1).nonempty
    exact starts u hu v hv x hx (eq ▸ hx)
  have maps : Set.MapsTo Strip.start W F := fun _ hu => hu.1
  have finite := split.finite.of_injOn maps injective
  have count := Set.ncard_le_ncard_of_injOn Strip.start (fun _ hu => maps hu)
    injective split.finite
  have bounded : ∃ k : ℕ, ∀ u ∈ W, u.len ≤ k := by
    let L := finite.toFinset.image Strip.len
    refine ⟨L.sup id, fun u hu => ?_⟩
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (finite.mem_toFinset.mpr hu))
  obtain ⟨k, hk⟩ := bounded
  obtain ⟨finRows, _⟩ := strip_count finite hk
  refine ⟨W, ⟨finite, valid, ?_, ?_, finRows⟩, count⟩
  · rintro u hu i hi _ ⟨x, hx, rfl⟩
    cases i with
    | zero =>
      have atStart : x ∈ startDomain D P := split.union ▸ Set.mem_sUnion_of_mem hx hu.1
      change u.route x 0 ∈ D
      rw [(valid _ hu).beginAt x hx]
      exact atStart.1
    | succ i =>
      have enters := ((valid _ hu).trace x hx).1 i hi
      have inD := source _ _ (p.reverse _ _ enters)
      simpa only [other_other] using flip _ inD
  · intro z hz
    obtain ⟨x, inD, n, complete, direction, i, hi, atZ⟩ :=
      oriented_start_through p source flip sep few z hz
    have start : x ∈ startDomain D P := ⟨inD, complete.2.1⟩
    obtain ⟨I, hI, xI⟩ := Set.mem_sUnion.mp (split.union.symm ▸ start)
    let v : Strip := ⟨I,n,route P⟩
    have hv : v ∈ W := ⟨hI,rfl,spread I hI x xI _ complete direction⟩
    have atV : lies v i z := ⟨x,xI,atZ⟩
    refine ⟨(v,i), ⟨⟨hv,hi⟩,atV⟩, ?_⟩
    rintro ⟨w,j⟩ ⟨⟨hw,hj⟩,atW⟩
    obtain ⟨sameW,sameI⟩ := strip_no_overlap p valid starts hw hv hj hi atW atV
    exact Prod.ext sameW sameI

end Lax610153Proofs.MateTiling
