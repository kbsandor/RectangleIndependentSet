import Lax610153.PlaneNet

namespace Lax610153Proofs
open Lax610153.CellGrid Lax610153.PlaneNet

private theorem cycle_edge_ne {H : Net} (d : Drawing H) {p q : Site} (e : H p q) : p ≠ q := by
  intro same
  subst q
  rcases d.unit e with eastward | northward | westward | southward
  · have bad := congrArg Prod.fst eastward
    change p.1+1 = p.1 at bad
    omega
  · have bad := congrArg Prod.snd northward
    change p.2+1 = p.2 at bad
    omega
  · have bad := congrArg Prod.fst westward
    change p.1+1 = p.1 at bad
    omega
  · have bad := congrArg Prod.snd southward
    change p.2+1 = p.2 at bad
    omega

private theorem other_neighbor {H : Net} {p q : Site} (degree : twoAt H p) (e : H p q) :
    ∃ r, H p r ∧ r ≠ q := by
  obtain ⟨a,b,ne,exactly⟩ := degree
  rcases (exactly q).mp e with rfl | rfl
  · exact ⟨b,(exactly b).mpr (Or.inr rfl),ne.symm⟩
  · exact ⟨a,(exactly a).mpr (Or.inl rfl),ne⟩

private theorem only_neighbors {H : Net} {p a b z : Site} (degree : twoAt H p)
    (ea : H p a) (eb : H p b) (ne : a ≠ b) (ez : H p z) : z = a ∨ z = b := by
  obtain ⟨x,y,_,exactly⟩ := degree
  obtain ax | ay := (exactly a).mp ea <;> obtain bx | by' := (exactly b).mp eb
  · exact (ne (ax.trans bx.symm)).elim
  · exact ((exactly z).mp ez).imp (fun h => h.trans ax.symm) (fun h => h.trans by'.symm)
  · exact ((exactly z).mp ez).elim (fun h => Or.inr (h.trans bx.symm))
      (fun h => Or.inl (h.trans ay.symm))
  · exact (ne (ay.trans by'.symm)).elim

private theorem cycle_walk {H : Net} (d : Drawing H)
    (degree : ∀ p ∈ support H, twoAt H p) {p q : Site} (start : H p q) :
    ∃ x : ℕ → Site, x 0 = p ∧ (∀ i, H (x i) (x (i+1))) ∧ ∀ i, x (i+2) ≠ x i := by
  classical
  have chooseNeighbor (u v : Site) (edge : H u v) : ∃ w, H v w ∧ w ≠ u :=
    other_neighbor (degree v ⟨u,d.sym edge⟩) (d.sym edge)
  let next (u v : Site) : Site :=
    if edge : H u v then (chooseNeighbor u v edge).choose else u
  have nextGood (u v : Site) (edge : H u v) : H v (next u v) ∧ next u v ≠ u := by
    simpa only [next,dif_pos edge] using (chooseNeighbor u v edge).choose_spec
  let state (i : ℕ) : Site × Site :=
    Nat.rec (p,q) (fun _ st => (st.2,next st.1 st.2)) i
  have adjacent (i : ℕ) : H (state i).1 (state i).2 := by
    induction i with
    | zero => exact start
    | succ i ih => exact (nextGood _ _ ih).1
  let x (i : ℕ) := (state i).1
  exact ⟨x,rfl,adjacent,fun i => (nextGood _ _ (adjacent i)).2⟩

private theorem walk_repeat {H : Net} (d : Drawing H) {x : ℕ → Site}
    (step : ∀ i, H (x i) (x (i+1))) : ∃ j : ℕ, ∃ i < j, x i = x j := by
  classical
  by_contra noRepeat
  have injective : Function.Injective x := by
    intro i j eq
    rcases lt_trichotomy i j with ij | same | ji
    · exact (noRepeat ⟨j,i,ij,eq⟩).elim
    · exact same
    · exact (noRepeat ⟨i,j,ji,eq.symm⟩).elim
  let U := d.fin.toFinset
  have mapped : Set.MapsTo x (↑(Finset.range (U.card+1)) : Set ℕ) (↑U : Set Site) :=
    fun i _ => d.fin.mem_toFinset.mpr ⟨x (i+1),step i⟩
  have contradiction := Finset.card_le_card_of_injOn x mapped injective.injOn
  simp only [Finset.card_range] at contradiction
  omega

/-- A finite connected degree-two drawing has a cyclic list of distinct
vertices, and every edge of the drawing is one of its consecutive pairs. -/
theorem order_cycle {H : Net} (cy : cycle H) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ x : ℕ → Site, x n = x 0 ∧ Set.InjOn x (Set.Iio n) ∧
      ∀ p q, H p q ↔ ∃ i < n, (p = x i ∧ q = x (i+1)) ∨ (p = x (i+1) ∧ q = x i) := by
  classical
  obtain ⟨drawing,⟨p,q,edge⟩,connected,degree⟩ := cy
  obtain ⟨x,_,steps,turns⟩ := cycle_walk drawing degree edge
  let repeats (j : ℕ) := ∃ i < j, x i = x j
  have existsRepeat : ∃ j, repeats j := walk_repeat drawing steps
  let n := Nat.find existsRepeat
  obtain ⟨i,hin,returned⟩ := Nat.find_spec existsRepeat
  change i < n at hin
  change x i = x n at returned
  have noEarlier {j : ℕ} (hj : j < n) : ¬ repeats j :=
    fun h => hj.not_ge (Nat.find_min' existsRepeat h)
  have injective : Set.InjOn x (Set.Iio n) := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with jk | same | kj
    · exact (noEarlier hk ⟨j,jk,eq⟩).elim
    · exact same
    · exact (noEarlier hj ⟨k,kj,eq.symm⟩).elim
  have distinct (j : ℕ) : x j ≠ x (j+1) := cycle_edge_ne drawing (steps j)
  have supportX (j : ℕ) : x j ∈ support H := ⟨x (j+1),steps j⟩
  have startIndex : i = 0 := by
    by_contra nonzero
    have prior : i-1+1 = i := by omega
    have nPrior : n-1+1 = n := by omega
    have nextBefore : i+1 < n := by
      apply lt_of_le_of_ne (by omega)
      intro nextEnd
      exact distinct i (returned.trans (congrArg x nextEnd).symm)
    have first : H (x i) (x (i-1)) :=
      drawing.sym (by simpa only [prior] using steps (i-1))
    have after : H (x i) (x (i+1)) := steps i
    have last : H (x i) (x (n-1)) := by
      apply drawing.sym
      rw [returned]
      simpa only [nPrior] using steps (n-1)
    have separated : x (i-1) ≠ x (i+1) := by
      have shifted : i-1+2 = i+1 := by omega
      exact fun eq => turns (i-1) ((congrArg x shifted).trans eq.symm)
    rcases only_neighbors (degree _ (supportX i)) first after separated last with same | same
    · have eq := injective (Set.mem_Iio.mpr (by omega : n-1 < n))
        (Set.mem_Iio.mpr (by omega : i-1 < n)) same
      omega
    · have eq := injective (Set.mem_Iio.mpr (by omega : n-1 < n))
        (show i+1 ∈ Set.Iio n from nextBefore) same
      have closes : i+2 = n := by omega
      exact turns i ((congrArg x closes).trans returned.symm)
  have closed : x n = x 0 := returned.symm.trans (congrArg x startIndex)
  have three : 3 ≤ n := by
    by_contra! small
    have positive : 0 < n := by omega
    have cases : n = 1 ∨ n = 2 := by omega
    rcases cases with one | two
    · exact distinct 0 (closed.symm.trans (congrArg x one))
    · exact turns 0 ((congrArg x two).symm.trans closed)
  have lastIndex : n-1+1 = n := by omega
  have lastStep : H (x (n-1)) (x 0) := by simpa only [lastIndex,closed] using steps (n-1)
  have indexedEdges (j : ℕ) (hj : j < n) (z : Site) (ez : H (x j) z) :
      ∃ k < n, (x j = x k ∧ z = x (k+1)) ∨ (x j = x (k+1) ∧ z = x k) := by
    by_cases first : j = 0
    · subst j
      have distinctEnds : x 1 ≠ x (n-1) := by
        intro eq
        have same := injective (Set.mem_Iio.mpr (by omega : 1 < n))
          (Set.mem_Iio.mpr (by omega : n-1 < n)) eq
        omega
      rcases only_neighbors (degree _ (supportX 0)) (steps 0) (drawing.sym lastStep)
          distinctEnds ez with hz | hz
      · exact ⟨0,by omega,Or.inl ⟨rfl,hz⟩⟩
      · exact ⟨n-1,by omega,Or.inr ⟨by rw [lastIndex,closed],hz⟩⟩
    · have prior : j-1+1 = j := by omega
      have er : H (x j) (x (j-1)) := drawing.sym (by simpa only [prior] using steps (j-1))
      have distinctEnds : x (j-1) ≠ x (j+1) := by
        have shifted : j-1+2 = j+1 := by omega
        exact fun eq => turns (j-1) ((congrArg x shifted).trans eq.symm)
      rcases only_neighbors (degree _ (supportX j)) er (steps j) distinctEnds ez with hz | hz
      · exact ⟨j-1,by omega,Or.inr ⟨by rw [prior],hz⟩⟩
      · exact ⟨j,hj,Or.inl ⟨rfl,hz⟩⟩
  let onCycle (p : Site) := ∃ j < n, x j = p
  have neighborIn {a b : Site} (ha : onCycle a) (e : H a b) : onCycle b := by
    obtain ⟨j,hj,rfl⟩ := ha
    obtain ⟨k,hk,ends⟩ := indexedEdges j hj b e
    rcases ends with ⟨_,hb⟩ | ⟨_,hb⟩
    · by_cases last : k+1 = n
      · exact ⟨0,by omega,closed.symm.trans ((congrArg x last).symm.trans hb.symm)⟩
      · exact ⟨k+1,by omega,hb.symm⟩
    · exact ⟨k,hk,hb.symm⟩
  have component (z : Site) (hz : z ∈ support H) : onCycle z := by
    have path := connected (x 0) (supportX 0) z hz
    induction path with
    | refl => exact ⟨0,by omega,rfl⟩
    | tail _ e ih => exact neighborIn (ih ⟨_,e⟩) e
  refine ⟨n,three,x,closed,injective,fun p q => ?_⟩
  constructor
  · intro edge
    obtain ⟨j,hj,rfl⟩ := component p ⟨q,edge⟩
    exact indexedEdges j hj q edge
  · rintro ⟨j,_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact steps j
    · exact drawing.sym (steps j)

end Lax610153Proofs
