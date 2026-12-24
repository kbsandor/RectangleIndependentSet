import Lax610153.Strips
import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.PathUniqueness
import Lax610153Proofs.RandomMate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lax610153Proofs.MateWalk

open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Strips Lax610153.Availability
open scoped Classical

/-- True chooses the final outgoing copy. False chooses the free
copy opposite the initial outgoing copy. -/
def chosenEnd (U : Set Strip) (choose : Strip → Bool) (x : Tick) : Prop :=
  ∃ s ∈ U, ∃ t ∈ s.start, x = if choose s then s.route t s.len else other (s.route t 0)

def noJourney (P Q : System) : Prop :=
  ∀ x y u v k, Q u x → Q y v → ¬ journey P k (other x) y

def join (P Q : System) : System := fun x y => P x y ∨ Q x y

noncomputable def indices (E : System) (a : ℕ → Tick) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (newAt E a)

def atMost (P E : System) (c : ℕ) : Prop :=
  ∀ n a, follows P n a → (indices E a n).card ≤ c

private theorem chosen_stop {P : System} {U : Set Strip}
    (valid : ∀ s ∈ U, Path P s) {choose : Strip → Bool} {x : Tick}
    (c : chosenEnd U choose x) : stop P x := by
  obtain ⟨s,hs,t,ht,rfl⟩ := c
  have complete := (valid s hs).trace t ht
  cases h : choose s
  · simpa only [h, Bool.false_eq_true, if_false] using complete.2.1
  · simpa only [h, if_true] using complete.2.2

private theorem stop_journey_end {P : System} (paired : Paired P)
    {n : ℕ} {a : ℕ → Tick} (completeA : complete P n a)
    {x y : Tick} {k : ℕ} (start : x = a 0) (endStop : stop P y)
    (path : journey P k x y) : y = a n := by
  obtain ⟨b,hb,first,last⟩ := journey_run path
  have completeB : complete P k b := ⟨hb, by rw [first,start]; exact completeA.2.1,
    by rw [last]; exact endStop⟩
  obtain ⟨_,same,eq⟩ := path_unique paired completeA completeB (i:=0) (j:=0)
    (Nat.zero_le _) (Nat.zero_le _) ((first.trans start).symm)
  subst k
  exact last.symm.trans (eq n le_rfl).symm

private theorem opposite_rows_impossible {P : System} {U : Set Strip} {D : Set Tick}
    (tiling : Tiling D P U) {s t : Strip} (hs : s ∈ U) (ht : t ∈ U)
    {x y : Tick} (hx : x ∈ s.start) (hy : y ∈ t.start)
    {i j : ℕ} (hi : i ≤ s.len) (hj : j ≤ t.len)
    (flip : s.route x i = other (t.route y j)) : False := by
  have mem : s.route x i ∈ D := tiling.inside s hs i hi ⟨x,hx,rfl⟩
  have pos : (s.route x i).1 = (t.route y j).1 := by
    simpa only [other] using (congrArg Prod.fst flip)
  obtain ⟨u,_,unique⟩ := tiling.rows _ mem
  have same : (s,i) = (t,j) :=
    (unique (s,i) ⟨⟨hs,hi⟩,x,hx,rfl⟩).trans
      (unique (t,j) ⟨⟨ht,hj⟩,y,hy,pos.symm⟩).symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  have bit := ((tiling.valid s hs).interval i hi).fixed _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have neq : (other (s.route y i)).2 ≠ (s.route y i).2 := by
    change (!(s.route y i).2) ≠ (s.route y i).2
    cases (s.route y i).2 <;> decide
  exact neq ((congrArg Prod.snd flip).symm.trans bit.2)

/-- Incident mate choices preclude any old journey between them.
The uniqueness clause identifies the strip and row, then the outgoing
copy bit excludes two chosen ends even on an isolated row. -/
theorem chosen_end_no_journey {P : System} {U : Set Strip} {D : Set Tick}
    (paired : Paired P) (tiling : Tiling D P U) {choose : Strip → Bool} {x y : Tick}
    (first : chosenEnd U choose x) (last : chosenEnd U choose y) (k : ℕ) :
    ¬ journey P k (other x) y := by
  intro path
  have stopY := chosen_stop tiling.valid last
  obtain ⟨s,hs,u,hu,hx⟩ := first
  obtain ⟨t,ht,v,hv,hy⟩ := last
  have completeA := (tiling.valid s hs).trace u hu
  cases b : choose s
  · have start : other x = s.route u 0 := by
      rw [hx,b]; simp only [Bool.false_eq_true,if_false,other_other]
    have terminal := stop_journey_end paired completeA start stopY path
    have mem := tiling.inside s hs s.len le_rfl ⟨u,hu,rfl⟩
    obtain ⟨w,_,uniq⟩ := tiling.rows _ mem
    have tIndex : ∃ j ≤ t.len, (t.route v j).1 = (s.route u s.len).1 := by
      cases c : choose t
      · exact ⟨0,Nat.zero_le _,by
          have eq := congrArg Prod.fst (hy.symm.trans terminal)
          simpa only [c,Bool.false_eq_true,if_false,other] using eq⟩
      · exact ⟨t.len,le_rfl,by
          simpa only [c,if_true] using (congrArg Prod.fst (hy.symm.trans terminal))⟩
    obtain ⟨j,hj,pos⟩ := tIndex
    have same : s = t := congrArg Prod.fst ((uniq (s,s.len) ⟨⟨hs,le_rfl⟩,u,hu,rfl⟩).trans
      (uniq (t,j) ⟨⟨ht,hj⟩,v,hv,pos⟩).symm)
    have c : choose t = false := same ▸ b
    have flip : s.route u s.len = other (t.route v 0) := by
      simpa only [c,Bool.false_eq_true,if_false] using terminal.symm.trans hy
    exact opposite_rows_impossible tiling hs ht hu hv le_rfl (Nat.zero_le _) flip
  · have rev := reverse_complete paired completeA
    have start : other x = flipPath s.len (s.route u) 0 := by
      rw [hx,b]; simp only [if_true,flipPath,Nat.sub_zero]
    have terminal := stop_journey_end paired rev start stopY path
    simp only [flipPath,Nat.sub_self] at terminal
    have mem := tiling.inside s hs 0 (Nat.zero_le _) ⟨u,hu,rfl⟩
    obtain ⟨w,_,uniq⟩ := tiling.rows _ mem
    have tIndex : ∃ j ≤ t.len, (t.route v j).1 = (s.route u 0).1 := by
      cases c : choose t
      · exact ⟨0,Nat.zero_le _,by
          have eq := congrArg Prod.fst (hy.symm.trans terminal)
          simpa only [c,Bool.false_eq_true,if_false,other] using eq⟩
      · exact ⟨t.len,le_rfl,by
          simpa only [c,if_true,other] using (congrArg Prod.fst (hy.symm.trans terminal))⟩
    obtain ⟨j,hj,pos⟩ := tIndex
    have same : s = t := congrArg Prod.fst ((uniq (s,0) ⟨⟨hs,Nat.zero_le _⟩,u,hu,rfl⟩).trans
      (uniq (t,j) ⟨⟨ht,hj⟩,v,hv,pos⟩).symm)
    have c : choose t = true := same ▸ b
    have flip : t.route v t.len = other (s.route u 0) := by
      simpa only [c,if_true] using hy.symm.trans terminal
    exact opposite_rows_impossible tiling ht hs hv hu le_rfl (Nat.zero_le _) flip

theorem no_journey_of_tiling {P Q : System} {U : Set Strip} {D : Set Tick}
    (paired : Paired P) (tiling : Tiling D P U) {choose : Strip → Bool}
    (selected : ∀ x y, Q x y → chosenEnd U choose x ∧ chosenEnd U choose y) :
    noJourney P Q :=
  fun _ _ _ _ k incoming outgoing =>
    chosen_end_no_journey paired tiling (selected _ _ incoming).2 (selected _ _ outgoing).1 k

private theorem hop_unique {P Q : System} (no : noJourney P Q)
    {n : ℕ} {a : ℕ → Tick} (walk : follows (join P Q) n a)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (left : Q (a i) (other (a (i+1)))) (right : Q (a j) (other (a (j+1)))) : i = j := by
  have notBefore (i j : ℕ) (iBefore : i < j) (jn : j < n)
      (first : Q (a i) (other (a (i+1)))) (last : Q (a j) (other (a (j+1)))) : False := by
    let hit (k : ℕ) := i < k ∧ k < n ∧ Q (a k) (other (a (k+1)))
    let witness : ∃ k, hit k := ⟨j,iBefore,jn,last⟩
    let k := Nat.find witness
    have hk : hit k := Nat.find_spec witness
    have gap : follows P (k-(i+1)) (fun l => a (i+1+l)) := by
      intro l hl
      have lt : i+1+l < k := by omega
      have edge := walk (i+1+l) (lt.trans hk.2.1)
      apply (edge.resolve_right ?_)
      intro bad
      exact Nat.find_min witness lt ⟨by omega,lt.trans hk.2.1,bad⟩
    have finish : i+1+(k-(i+1)) = k := by have := hk.1; omega
    have middle : journey P (k-(i+1)) (a (i+1)) (a k) := by
      simpa only [Nat.add_zero,finish] using follows_journey gap
    exact no _ _ _ _ _ first hk.2.2 (by simpa only [other_other] using middle)
  rcases lt_trichotomy i j with earlier | same | later
  · exact (notBefore i j earlier hj left right).elim
  · exact same
  · exact (notBefore j i later hi right left).elim

/-- A walk in a simultaneous mate join uses at most one selected step. -/
theorem at_most_one_join {P Q : System} (no : noJourney P Q)
    {n : ℕ} {a : ℕ → Tick} (walk : follows (join P Q) n a)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (first : Q (a i) (other (a (i+1)))) (second : Q (a j) (other (a (j+1)))) : i = j :=
  hop_unique no walk hi hj first second

/-- The unoriented fresh-index count agrees with directed Q-steps
when Q is symmetric. -/
theorem joined_step_card {P Q : System} (no : noJourney P Q)
    (reverse : ∀ x y, Q x y → Q y x)
    {n : ℕ} {a : ℕ → Tick} (walk : follows (join P Q) n a) :
    (indices Q a n).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro i j hi hj
  have unpack {k : ℕ} (h : k ∈ indices Q a n) :
      k < n ∧ Q (a k) (other (a (k+1))) := by
    obtain ⟨within,edge⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp within,edge.elim id (reverse _ _)⟩
  exact at_most_one_join no walk (unpack hi).1 (unpack hj).1 (unpack hi).2 (unpack hj).2

theorem atMost_zero {P E₀ : System}
    (old : ∀ x y, P x y → ¬ (E₀ x y ∨ E₀ y x)) : atMost P E₀ 0 := by
  intro n a walk
  have empty : indices E₀ a n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨within,fresh⟩ := Finset.mem_filter.mp hi
    exact old _ _ (walk i (Finset.mem_range.mp within)) fresh
  simp [empty]

private theorem indices_append (E : System) (a : ℕ → Tick) (l r : ℕ) :
    (indices E a (l+r)).card ≤ (indices E a l).card +
      (indices E (fun i => a (l+i)) r).card := by
  let A := indices E a l
  let B := indices E (fun i => a (l+i)) r
  have sub : indices E a (l+r) ⊆ A ∪ B.image (fun i => l+i) := by
    intro k hk
    simp only [indices,Finset.mem_filter,Finset.mem_range] at hk
    by_cases left : k < l
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr left,hk.2⟩)
    · apply Finset.mem_union_right
      have eq : l+(k-l) = k := by omega
      apply Finset.mem_image.mpr
      refine ⟨k-l,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,eq⟩
      simpa only [newAt,← Nat.add_assoc,eq] using hk.2
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))

/-- Each of the two old pieces contributes at most c fresh steps,
and the single possible mate edge contributes at most one. -/
theorem mate_step_bound {P Q E₀ : System} {c : ℕ}
    (no : noJourney P Q) (oldBound : atMost P E₀ c) :
    atMost (join P Q) E₀ (2*c+1) := by
  intro n a walk
  by_cases any : ∃ j < n, Q (a j) (other (a (j+1)))
  · obtain ⟨j,hj,edge⟩ := any
    have before : follows P j a := by
      intro i hi
      have hn := hi.trans hj
      exact (walk i hn).resolve_right (fun q =>
        hi.ne (at_most_one_join no walk hn hj q edge))
    let tail (i : ℕ) := a (j+1+i)
    have after : follows P (n-(j+1)) tail := by
      intro i hi
      have hn : j+1+i < n := by omega
      have old := (walk (j+1+i) hn).resolve_right (fun q => by
        have same := at_most_one_join no walk hn hj q edge
        omega)
      exact old
    have mid : (indices E₀ (fun i => a (j+i)) 1).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range 1)
    have head : (indices E₀ a (j+1)).card ≤ c+1 :=
      (indices_append E₀ a j 1).trans (Nat.add_le_add (oldBound _ _ before) mid)
    have total := indices_append E₀ a (j+1) (n-(j+1))
    rw [show j+1+(n-(j+1)) = n by omega] at total
    exact total.trans ((Nat.add_le_add head (oldBound _ _ after)).trans (by omega))
  · have only : follows P n a := fun i hi =>
      (walk i hi).resolve_right (fun q => any ⟨i,hi,q⟩)
    exact (oldBound _ _ only).trans (by omega)

theorem atMost_mono {P Q E₀ : System} {c : ℕ}
    (sub : ∀ x y, P x y → Q x y) (bound : atMost Q E₀ c) : atMost P E₀ c :=
  fun n a walk => bound n a (fun i hi => sub _ _ (walk i hi))

/-- Restricting edges, refining intervals and setting aside newly
closed circuits cannot increase the path bound in a mate round. -/
theorem mate_round_bound {P Q : ℕ → System} {E₀ : System} {r : ℕ}
    (initial : atMost (P 0) E₀ 0)
    (no : ∀ i < r, noJourney (P i) (Q i))
    (sub : ∀ i < r, ∀ x y, P (i+1) x y → join (P i) (Q i) x y) :
    atMost (P r) E₀ (2^r-1) := by
  have each : ∀ i ≤ r, atMost (P i) E₀ (2^i-1) := by
    intro i
    induction i with
    | zero => intro _; simpa using initial
    | succ i ih =>
      intro le
      have lt : i < r := by omega
      have bound := atMost_mono (sub i lt) (mate_step_bound (no i lt) (ih lt.le))
      have power : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
      rw [pow_succ, show (2:ℕ)^i*2-1 = 2*(2^i-1)+1 by omega]
      exact bound
  exact each r le_rfl

/-- One circuit row-word consists of an open path and its single closing
edge. The closing edge can add one fresh step. -/
theorem closed_pass_bound {P E₀ : System} {c k : ℕ} {a : ℕ → Tick}
    (bound : atMost P E₀ c) (pass : follows P k a) :
    (indices E₀ a (k+1)).card ≤ c+1 := by
  exact (indices_append E₀ a k 1).trans (Nat.add_le_add (bound _ _ pass)
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range 1)))

/-- Count fresh steps by their actual row in one circuit. This handles
walks whose first or last pass is partial as well as whole traversals. -/
theorem traversals_bound {E₀ : System} {a word : ℕ → Tick} {n k limit c : ℕ}
    (row : ℕ → ℕ)
    (locate : ∀ i ∈ indices E₀ a n, row i ∈ indices E₀ word (k+1))
    (visits : ∀ j ∈ indices E₀ word (k+1),
      ((indices E₀ a n).filter (fun i => row i = j)).card ≤ limit)
    (pass : (indices E₀ word (k+1)).card ≤ c) :
    (indices E₀ a n).card ≤ limit*c := by
  rw [Finset.card_eq_sum_card_fiberwise locate]
  exact ((Finset.sum_le_sum fun j hj => visits j hj).trans_eq (by simp [Nat.mul_comm])).trans
    (Nat.mul_le_mul_left _ pass)

/-- Closing a path after at most the certified number of mate rounds,
and visiting each circuit edge at most m² times, gives the new base. -/
theorem contraction_walk_base {m r : ℕ} (hm : 2 ≤ m) (roundLimit : r ≤ Lax610153.RandomMate.rounds m)
    {P E₀ : System} (bound : atMost P E₀ (2^r-1))
    {a word : ℕ → Tick} {n k : ℕ} (pass : follows P k word) (row : ℕ → ℕ)
    (locate : ∀ i ∈ indices E₀ a n, row i ∈ indices E₀ word (k+1))
    (visits : ∀ j ∈ indices E₀ word (k+1),
      ((indices E₀ a n).filter (fun i => row i = j)).card ≤ m^2) :
    (indices E₀ a n).card < 8*m^5+1 := by
  have once := closed_pass_bound bound pass
  have positive : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
  rw [show (2:ℕ)^r-1+1 = 2^r by omega] at once
  exact ((traversals_bound row locate visits once).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) roundLimit)).trans
      (contraction_step_bound hm))).trans_lt (Nat.lt_succ_self _)

end Lax610153Proofs.MateWalk
