import Lax610153Proofs.Ranking
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log

namespace Lax610153Proofs

open Lax610153.Ranking

private def mergeWithCount {α : Type} (le : α → α → Bool) :
    List α → List α → List α × ℕ
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs, y::ys =>
    if le x y then
      let r := mergeWithCount le xs (y::ys)
      (x::r.1,r.2+1)
    else
      let r := mergeWithCount le (x::xs) ys
      (y::r.1,r.2+1)
termination_by xs ys => xs.length + ys.length

private theorem mergeWithCount_spec {α : Type} (le : α → α → Bool) :
    ∀ xs ys : List α, (mergeWithCount le xs ys).1 = List.merge xs ys le ∧
      (mergeWithCount le xs ys).2 ≤ xs.length+ys.length
  | [], ys => by simp [mergeWithCount]
  | x::xs, [] => by simp [mergeWithCount]
  | x::xs, y::ys => by
    by_cases h : le x y = true
    · obtain ⟨same,cost⟩ := mergeWithCount_spec le xs (y::ys)
      simp only [mergeWithCount,List.cons_merge_cons,if_pos h,List.length_cons]
      exact ⟨congrArg (List.cons x) same,by simp only [List.length_cons] at cost; omega⟩
    · obtain ⟨same,cost⟩ := mergeWithCount_spec le (x::xs) ys
      simp only [mergeWithCount,List.cons_merge_cons,if_neg h,List.length_cons]
      exact ⟨congrArg (List.cons y) same,by simp only [List.length_cons] at cost; omega⟩
termination_by xs ys => xs.length + ys.length

private def mergeSortWithCount {α : Type} (le : α → α → Bool) : List α → List α × ℕ
  | [] => ([],0)
  | [x] => ([x],0)
  | x::y::xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs, rfl⟩
    have := by simpa using lr.1.2
    have := by simpa using lr.2.2
    let left := mergeSortWithCount le lr.1.1
    let right := mergeSortWithCount le lr.2.1
    let out := mergeWithCount le left.1 right.1
    (out.1,left.2+right.2+out.2)
termination_by xs => xs.length

private theorem mergeSortWithCount_eq {α : Type} (le : α → α → Bool) :
    ∀ xs : List α, (mergeSortWithCount le xs).1 = xs.mergeSort le
  | [] => by simp [mergeSortWithCount]
  | [x] => by simp [mergeSortWithCount]
  | x::y::xs => by
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs, rfl⟩
    have leftSize := by simpa using lr.1.2
    have rightSize := by simpa using lr.2.2
    have left := mergeSortWithCount_eq le lr.1.1
    have right := mergeSortWithCount_eq le lr.2.1
    rw [mergeSortWithCount, List.mergeSort]
    change (mergeWithCount le (mergeSortWithCount le lr.1.1).1
      (mergeSortWithCount le lr.2.1).1).1 = _
    rw [(mergeWithCount_spec le _ _).1,left,right]
termination_by xs => xs.length

private theorem mergeSortWithCount_depth {α : Type} (le : α → α → Bool)
    (d : ℕ) (xs : List α) (small : xs.length ≤ 2^d) :
    (mergeSortWithCount le xs).2 ≤ xs.length*d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [mergeSortWithCount]
    | cons x xs =>
      cases xs with
      | nil => simp [mergeSortWithCount]
      | cons y ys => simp at small
  | succ d ih =>
    cases xs with
    | nil => simp [mergeSortWithCount]
    | cons x xs =>
      cases xs with
      | nil => simp [mergeSortWithCount]
      | cons y xs =>
        let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs, rfl⟩
        have leftSize := lr.1.2
        have rightSize := lr.2.2
        have splitSize : lr.1.1.length+lr.2.1.length = (x::y::xs).length := by omega
        rw [Nat.pow_succ] at small
        have leftSmall : lr.1.1.length ≤ 2^d := by omega
        have rightSmall : lr.2.1.length ≤ 2^d := by omega
        have left := ih _ leftSmall
        have right := ih _ rightSmall
        have merge := (mergeWithCount_spec le (mergeSortWithCount le lr.1.1).1
          (mergeSortWithCount le lr.2.1).1).2
        rw [mergeSortWithCount_eq,mergeSortWithCount_eq,List.length_mergeSort,
          List.length_mergeSort,splitSize] at merge
        rw [mergeSortWithCount]
        change ((mergeSortWithCount le lr.1.1).2+(mergeSortWithCount le lr.2.1).2) +
          (mergeWithCount le (mergeSortWithCount le lr.1.1).1
            (mergeSortWithCount le lr.2.1).1).2 ≤ (x::y::xs).length*(d+1)
        rw [mergeSortWithCount_eq,mergeSortWithCount_eq]
        calc
          _ ≤ (lr.1.1.length*d+lr.2.1.length*d)+(x::y::xs).length :=
            Nat.add_le_add (Nat.add_le_add left right) merge
          _ = (x::y::xs).length*(d+1) := by rw [← Nat.add_mul,splitSize,Nat.mul_add,Nat.mul_one]

/-- Compare the coordinate once, then use endpoint kind and input
index only when that coordinate comparison returns equality. -/
private def endpointLE (x y : Key) : Bool :=
  match compare (ofLex x).1 (ofLex y).1 with
  | .lt => true
  | .gt => false
  | .eq => decide ((ofLex x).2 ≤ (ofLex y).2)

private theorem endpointLE_iff (x y : Key) : endpointLE x y = true ↔ x ≤ y := by
  rw [Prod.Lex.le_iff]
  rcases lt_trichotomy (ofLex x).1 (ofLex y).1 with lt | eq | gt
  · simp [endpointLE,compare_lt_iff_lt.mpr lt,lt]
  · simp [endpointLE,eq]
  · simp [endpointLE,compare_gt_iff_gt.mpr gt,gt.le,gt.ne.symm]

private def axisEndpointKeys {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) : List Key :=
  List.ofFn (fun i => startKey a (p i).lo i.val) ++
    List.ofFn (fun i => endKey a (p i).hi i.val)

private theorem axisEndpointKeys_set {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    (axisEndpointKeys a p).toFinset = axisKeys a p := by
  ext x
  simp [axisEndpointKeys,axisKeys,List.mem_ofFn]

private theorem axisEndpointKeys_nodup {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    (axisEndpointKeys a p).Nodup := by
  let idOf := fun k : Key => (ofLex (ofLex k).2).2
  let kind := fun k : Key => (ofLex (ofLex k).2).1
  unfold axisEndpointKeys
  apply List.nodup_append.mpr
  refine ⟨List.nodup_ofFn.mpr ?_, List.nodup_ofFn.mpr ?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg idOf h)
  · intro i j h
    exact Fin.ext (congrArg idOf h)
  · intro x hx y hy eq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    have clash := congrArg kind eq
    cases a <;> simp [kind,startKey,endKey] at clash

private theorem sorted_getElem_rank {α : Type} [LinearOrder α]
    {xs : List α} (ordered : xs.Pairwise (· < ·)) {x : α} (mem : x ∈ xs) :
    xs[rank xs.toFinset x]? = some x := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨ahead,tail⟩ := List.pairwise_cons.mp ordered
    by_cases h : y = x
    · subst y
      have empty : (ys.toFinset.filter (fun z => z < x)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain ⟨inList,lt⟩ := Finset.mem_filter.mp hz
        exact (lt_asymm lt (ahead _ (List.mem_toFinset.mp inList)))
      simp [rank,Finset.filter_insert,empty]
    · have m : x ∈ ys := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      have absent : y ∉ ys.toFinset.filter (fun z => z < x) := by
        intro hy
        exact (lt_irrefl y) (ahead _ (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1))
      have shift : rank (y::ys).toFinset x = rank ys.toFinset x + 1 := by
        rw [rank,rank,List.toFinset_cons,Finset.filter_insert,if_pos (ahead _ m),
          Finset.card_insert_of_notMem absent]
      rw [shift,List.getElem?_cons_succ]
      exact ih tail m

private def eventKey {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (i : Fin n)
    (upper : Bool) : Key :=
  if upper then endKey a (p i).hi i.val else startKey a (p i).lo i.val

private theorem eventKey_mem {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) (i : Fin n)
    (upper : Bool) : eventKey a p i upper ∈ axisEndpointKeys a p := by
  cases upper <;> simp [eventKey,axisEndpointKeys,List.mem_ofFn]

/-- A sorted list of (input index, is an end, rank), followed by its
coordinate comparison count. Assigning consecutive ranks by visiting
the sorted list requires no further coordinate comparisons. -/
def sortedAxisRanks {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    List (ℕ × Bool × ℕ) × ℕ :=
  let counted := mergeSortWithCount endpointLE (axisEndpointKeys a p)
  (counted.1.zipIdx.map (fun entry =>
    let tie := ofLex (ofLex entry.1).2
    (tie.2, decide (tie.1 = if a then 0 else 1), entry.2)), counted.2)

private theorem axisEndpoint_ordered {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    ((axisEndpointKeys a p).mergeSort endpointLE).Pairwise (· < ·) := by
  have compatible : ∀ x y z : Key, endpointLE x y → endpointLE y z → endpointLE x z :=
    fun _ _ _ hx hy => (endpointLE_iff _ _).mpr
      (((endpointLE_iff _ _).mp hx).trans ((endpointLE_iff _ _).mp hy))
  have total : ∀ x y : Key, endpointLE x y || endpointLE y x := by
    intro x y
    rw [Bool.or_eq_true]
    exact (le_total x y).imp (endpointLE_iff _ _).mpr (endpointLE_iff _ _).mpr
  have weak : ((axisEndpointKeys a p).mergeSort endpointLE).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort compatible total _).imp (fun h => (endpointLE_iff _ _).mp h)
  have different := (List.mergeSort_perm (axisEndpointKeys a p) endpointLE).nodup_iff.mpr
    (axisEndpointKeys_nodup a p)
  exact (List.pairwise_and_iff.mpr ⟨weak,different⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)

theorem sortedAxisRanks_exact {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ)
    (i : Fin n) (upper : Bool) :
    (sortedAxisRanks a p).1[endpoint a p (i,upper)]? =
      some (i.val,upper,endpoint a p (i,upper)) := by
  let xs := (axisEndpointKeys a p).mergeSort endpointLE
  have mem : eventKey a p i upper ∈ xs := List.mem_mergeSort.mpr (eventKey_mem _ _ _ _)
  have same : xs.toFinset = axisKeys a p := by
    ext k
    rw [← axisEndpointKeys_set, List.mem_toFinset,List.mem_toFinset,List.mem_mergeSort]
  have get := sorted_getElem_rank (axisEndpoint_ordered a p) mem
  change xs[rank xs.toFinset (eventKey a p i upper)]? = some (eventKey a p i upper) at get
  rw [same] at get
  have rankEq : rank (axisKeys a p) (eventKey a p i upper) = endpoint a p (i,upper) := by
    cases upper <;> rfl
  rw [rankEq] at get
  simp only [sortedAxisRanks,mergeSortWithCount_eq]
  change (xs.zipIdx.map _)[endpoint a p (i,upper)]? = _
  rw [List.getElem?_map,List.getElem?_zipIdx,get]
  cases a <;> cases upper <;> simp [eventKey,startKey,endKey]

theorem sortedAxisRanks_comparisons {n : ℕ} (a : Bool) (p : Fin n → Interval ℚ) :
    (sortedAxisRanks a p).2 ≤ 2*n*Nat.clog 2 (2*n) := by
  have count : (axisEndpointKeys a p).length = 2*n := by
    simp [axisEndpointKeys,Nat.two_mul]
  exact (mergeSortWithCount_depth endpointLE (Nat.clog 2 (2*n)) (axisEndpointKeys a p)
    (count.trans_le (Nat.le_pow_clog (by decide) _))).trans_eq (congrArg (· * _) count)

/-- The two sorted streams assign exactly the four ranks of every
indexed rectangle. The comparison bound applies to both conventions
and to repeated endpoints, including point and segment rectangles. -/
theorem rectangle_rank_sort {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) :
    let x := sortedAxisRanks a (fun i => (B i).x)
    let y := sortedAxisRanks a (fun i => (B i).y)
    x.2 + y.2 ≤ 4*n*Nat.clog 2 (2*n) ∧
    ∀ i, let R := rankBox a B i
      x.1[R.x.lo]? = some (i.val,false,R.x.lo) ∧
      x.1[R.x.hi]? = some (i.val,true,R.x.hi) ∧
      y.1[R.y.lo]? = some (i.val,false,R.y.lo) ∧
      y.1[R.y.hi]? = some (i.val,true,R.y.hi) := by
  refine ⟨?_,fun i => ⟨sortedAxisRanks_exact a _ i false,sortedAxisRanks_exact a _ i true,
    sortedAxisRanks_exact a _ i false,sortedAxisRanks_exact a _ i true⟩⟩
  exact (Nat.add_le_add (sortedAxisRanks_comparisons a _) (sortedAxisRanks_comparisons a _)).trans_eq
    (by rw [← Nat.add_mul, ← Nat.add_mul])

end Lax610153Proofs
