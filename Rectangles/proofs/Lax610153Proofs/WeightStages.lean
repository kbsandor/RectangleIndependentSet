import Lax610153.WeightStages
import Lax610153Proofs.PolyArray
import Lax610153Proofs.PolyEnumerate
import Lax610153Proofs.PolyTable
import Lax610153Proofs.SearchBound
import Lax610153Proofs.PolyMask
import Lax610153Proofs.BinAdd
import Lax610153Proofs.WeightOperations
import Lax610153Proofs.PolyRank

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.Ranking Lax610153.Records Lax610153.Definitions
open Lax610153.Tabulation Lax610153.DynamicProgram Lax610153.GridDescriptions
open Lax610153.WeightStages Lax263307.WeightedIndependentSet

private structure TableStage where
  n : ℕ
  W : ℕ
  ranked : Fin n → Box ℕ
  previous : Table n
  current : Family n
  tape : T
  code : Rep (tableInput W ranked previous current) tape
  large : 2 ≤ n
  positive : 0 < W
  capped : W ≤ n
  properRows : ∀ i, proper (ranked i)
  boundedCoordinates : rankedCoordinates ranked
  boundedTable : previous.card ≤ n^(13*W)

private def TableStage.base (i : TableStage) : ℕ := i.n^i.W

private theorem TableStage.two (i : TableStage) : 2 ≤ i.base :=
  i.large.trans (Nat.le_pow i.positive)

private def stageBudget : Ctx TableStage where
  base := TableStage.base
  tape := fun _ => .z
  two := TableStage.two
  fits := ⟨1, fun i => by simpa [size] using (show 1 ≤ i.base from by have := i.two; omega)⟩

private theorem stage_list_bound {A : Type} [Width A] (l : List A) {m : ℕ}
    (small : ∀ x ∈ l, len x ≤ m) : len l ≤ 1+l.length*(1+m) := by
  induction l with
  | nil => simp [show len ([] : List A) = 1 from rfl]
  | cons x l ih =>
    have h := small x (List.mem_cons_self ..)
    have more := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    rw [len_list_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem stage_family_bound {n : ℕ} (S : Family n) :
    len S ≤ 1+n*(2*n+2) := by
  have lenIndex (i : Fin n) (_ : i ∈ S) : len i ≤ 2*n+1 := by
    rw [len_fin]
    have := i.isLt
    omega
  have card : S.card ≤ n := by simpa using Finset.card_le_univ S
  calc
    _ ≤ 1+S.card*(1+(2*n+1)) := len_set_bound lenIndex
    _ ≤ 1+n*(2*n+2) := by
      rw [show 1+(2*n+1) = 2*n+2 by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _

private theorem stage_box_bound {n : ℕ} {R : Fin n → Box ℕ}
    (bounded : rankedCoordinates R) (j : Fin n) : len (R j) ≤ 16*n+7 := by
  obtain ⟨a,b,c,d⟩ := bounded j
  change len (boxFields (R j)) ≤ _
  simp only [boxFields, len_pair, len_nat]
  omega

private theorem stage_tape_bound : Bdd stageBudget.base (fun i => size i.tape) := by
  have nBound : Bdd stageBudget.base (fun i => i.n) :=
    ⟨1,fun i => by
      simpa [stageBudget, TableStage.base] using
        (Nat.le_pow i.positive : i.n ≤ i.n^i.W)⟩
  have one := bd_const stageBudget 1
  have natLen := bd_add (bd_mul (bd_const stageBudget 2) nBound) one
  have familyLen := bd_add one (bd_mul nBound (bd_add
    (bd_mul (bd_const stageBudget 2) nBound) (bd_const stageBudget 2)))
  have rankLen := bd_add (bd_mul (bd_const stageBudget 16) nBound) (bd_const stageBudget 7)
  have listLen := bd_add one (bd_mul nBound (bd_add one rankLen))
  have tableLen := bd_add one (bd_mul (bd_pow stageBudget 13)
    (bd_add one (bd_add (bd_add one familyLen) familyLen)))
  obtain ⟨k,hk⟩ := bd_add (bd_add one natLen)
    (bd_add (bd_add one natLen) (bd_add (bd_add one listLen)
      (bd_add (bd_add one tableLen) familyLen)))
  refine ⟨k,fun i => ?_⟩
  have listBound : len (List.ofFn i.ranked) ≤ 1+i.n*(1+(16*i.n+7)) := by
    have lengths := stage_list_bound (List.ofFn i.ranked) (m:=16*i.n+7) (fun j h => by
      obtain ⟨idx,rfl⟩ := List.mem_ofFn.mp h
      exact stage_box_bound i.boundedCoordinates idx)
    simpa only [List.length_ofFn] using lengths
  have tableBound : len i.previous ≤
      1+i.base^13*(1+(1+(1+i.n*(2*i.n+2))+(1+i.n*(2*i.n+2)))) := by
    have card : i.previous.card ≤ i.base^13 := by
      unfold TableStage.base
      rw [← pow_mul, Nat.mul_comm i.W 13]
      exact i.boundedTable
    have pairLen : ∀ x ∈ i.previous, len x ≤
        1+(1+i.n*(2*i.n+2))+(1+i.n*(2*i.n+2)) := by
      intro x _
      rw [len_pair]
      exact Nat.add_le_add (Nat.add_le_add_left (stage_family_bound x.1) 1)
        (stage_family_bound x.2)
    exact (len_set_bound pairLen).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _)
  change size i.tape ≤ stageBudget.base i ^ k
  rw [data_size i.code]
  apply le_trans _ (hk i)
  simp only [tableInput,len_pair,len_nat]
  have wBound : 2*i.W+1 ≤ 2*i.n+1 := by have := i.capped; omega
  have xBound := stage_family_bound i.current
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add_left wBound _)
    (Nat.add_le_add (Nat.add_le_add_left listBound _)
      (Nat.add_le_add (Nat.add_le_add_left tableBound _) xBound)))

private def stageContext : Ctx TableStage where
  base := TableStage.base
  tape := TableStage.tape
  two := TableStage.two
  fits := stage_tape_bound

private theorem table_stage_poly :
    Poly stageContext (fun i => tableOutput i.W i.ranked i.previous i.current) := by
  have read : Poly stageContext (fun i => tableInput i.W i.ranked i.previous i.current) := by
    apply poly_change (poly_tape stageContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact i.code
  have pn := poly_fst read
  have pw := poly_fst (poly_snd read)
  have tail := poly_snd (poly_snd read)
  have pr : Access stageContext TableStage.ranked := poly_array (poly_fst tail)
  have pt := poly_fst (poly_snd tail)
  have px := poly_snd (poly_snd tail)
  have pd := poly_enumerate pn pw pr TableStage.large ⟨1,fun i => by
    change i.n^i.W ≤ i.base^1
    simp [TableStage.base]⟩
  have bounds : Bdd stageContext.base
      (fun i => (generate (enumerate i.ranked i.W)
        (states (enumerate i.ranked i.W)).card i.W).card) := by
    refine ⟨13,fun i => (candidates_bound i.ranked i.properRows i.large i.W _ _).trans_eq ?_⟩
    simp [stageContext, TableStage.base, ← pow_mul, Nat.mul_comm]
  have gen := poly_generate pd pw bounds
  exact poly_pair (poly_states pd) (poly_entry_choices pd pw pr gen pt px)

/-- Produce a row's weight-independent candidates and its state list
from ranked rectangles and the previously chosen index families. The same
binary program works regardless of the weights that led to that table. -/
theorem rectangle_table_stages_time :
    ∃ (p : Prog) (d : ℕ), ∀ {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ)
      (T : Table n) (X : Family n) (tape : Lax610153.BitTree.T),
      Rep (tableInput W R T X) tape →
      2 ≤ n → 0 < W → W ≤ n → (∀ i, proper (R i)) → rankedCoordinates R →
      T.card ≤ n^(13*W) →
      ∃ out, Rep (tableOutput W R T X) out ∧ Eval p tape out (n^(d*W)) := by
  obtain ⟨p,d,run⟩ := table_stage_poly
  refine ⟨p,d,?_⟩
  intro n W R T X tape enc large positive capped ok coords small
  let i : TableStage := ⟨n,W,R,T,X,tape,enc,large,positive,capped,ok,coords,small⟩
  simpa [stageContext, TableStage.base, i, ← pow_mul, Nat.mul_comm W d] using run i

private structure ControlStage where
  stage : TableStage
  layer : ℕ
  winner : Family stage.n
  tape : T
  code : Rep (controlInput stage.W stage.ranked stage.previous stage.current layer winner) tape
  layerFits : layer ≤ stage.n

private def controlBudget : Ctx ControlStage where
  base := fun i => i.stage.base
  tape := fun _ => .z
  two := fun i => i.stage.two
  fits := ⟨1,fun i => by
    simpa [size] using (show 1 ≤ i.stage.base from by have := i.stage.two; omega)⟩

private theorem control_tape_bound : Bdd controlBudget.base (fun i => size i.tape) := by
  have nBound : Bdd controlBudget.base (fun i => i.stage.n) :=
    ⟨1,fun i => by
      simpa [controlBudget, TableStage.base] using
        (Nat.le_pow i.stage.positive : i.stage.n ≤ i.stage.n^i.stage.W)⟩
  have one := bd_const controlBudget 1
  have natLen := bd_add (bd_mul (bd_const controlBudget 2) nBound) one
  have familyLen := bd_add one (bd_mul nBound (bd_add
    (bd_mul (bd_const controlBudget 2) nBound) (bd_const controlBudget 2)))
  have sourceLen : Bdd controlBudget.base (fun i =>
      len (tableInput i.stage.W i.stage.ranked i.stage.previous i.stage.current)) := by
    obtain ⟨d,h⟩ := stage_tape_bound
    refine ⟨d,fun i => ?_⟩
    change len (tableInput i.stage.W i.stage.ranked i.stage.previous i.stage.current) ≤
      controlBudget.base i ^ d
    rw [← data_size i.stage.code]
    exact h i.stage
  obtain ⟨k,hk⟩ := bd_add (bd_add one sourceLen) (bd_add (bd_add one natLen) familyLen)
  refine ⟨k,fun i => ?_⟩
  change size i.tape ≤ controlBudget.base i ^ k
  rw [data_size i.code]
  apply le_trans _ (hk i)
  simp only [controlInput,len_pair,len_nat]
  have layerBound : 2*i.layer+1 ≤ 2*i.stage.n+1 := by have := i.layerFits; omega
  exact Nat.add_le_add le_rfl (Nat.add_le_add
    (Nat.add_le_add_left layerBound _) (stage_family_bound i.winner))

private def controlContext : Ctx ControlStage where
  base := fun i => i.stage.base
  tape := ControlStage.tape
  two := fun i => i.stage.two
  fits := control_tape_bound

private theorem table_control_poly :
    Poly controlContext (fun i =>
      controlOutput i.stage.W i.stage.ranked i.stage.previous i.stage.current i.layer i.winner) := by
  have read : Poly controlContext (fun i =>
      controlInput i.stage.W i.stage.ranked i.stage.previous i.stage.current i.layer i.winner) := by
    apply poly_change (poly_tape controlContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact i.code
  have old := poly_fst read
  have pn := poly_fst old
  have pw := poly_fst (poly_snd old)
  have tail := poly_snd (poly_snd old)
  have pr : Access controlContext (fun i => i.stage.ranked) := poly_array (poly_fst tail)
  have pt := poly_fst (poly_snd tail)
  have px := poly_snd (poly_snd tail)
  have layer := poly_fst (poly_snd read)
  have choice := poly_snd (poly_snd read)
  have pd := poly_enumerate (n := fun i : ControlStage => i.stage.n)
    (R := fun i => i.stage.ranked) pn pw pr (fun i => i.stage.large) ⟨1,fun i => by
    change i.stage.n^i.stage.W ≤ i.stage.base^1
    simp [TableStage.base]⟩
  let D (i : ControlStage) := enumerate i.stage.ranked i.stage.W
  have eq : TestsEq controlContext (fun i => Family i.stage.n) :=
    tests_set (A := fun i : ControlStage => Fin i.stage.n) (tests_fin controlContext (fun i => i.stage.n))
  have rows : Poly controlContext (fun i => (states (D i)).filter (fun Y => Y.card = i.layer+1)) := by
    refine poly_filter eq _ (poly_states pd) ?_
    intro J d r Y ext _ py
    exact poly_eq (poly_card py) (poly_next (poly_pull layer ext))
  have pairEq : TestsEq controlContext (fun i => Family i.stage.n × Family i.stage.n) :=
    tests_pair (c := controlContext) (A := fun i => Family i.stage.n)
      (B := fun i => Family i.stage.n) eq eq
  have record := poly_insert pairEq (poly_pair px choice) pt
  exact poly_pair rows record

/-- Find the current layer's state families, or insert one selected
family in the next table. Both outputs can be computed at the same
weight-independent stage cost. -/
theorem rectangle_table_control_time :
    ∃ (p : Prog) (d : ℕ), ∀ {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ)
      (previous : Table n) (X : Family n) (layer : ℕ) (winner : Family n)
      (priorTape tape : T), Rep (tableInput W R previous X) priorTape →
      Rep (controlInput W R previous X layer winner) tape →
      2 ≤ n → 0 < W → W ≤ n → (∀ i, proper (R i)) → rankedCoordinates R →
      previous.card ≤ n^(13*W) → layer ≤ n →
      ∃ out, Rep (controlOutput W R previous X layer winner) out ∧
        Eval p tape out (n^(d*W)) := by
  obtain ⟨p,d,run⟩ := table_control_poly
  refine ⟨p,d,?_⟩
  intro n W R previous X layer winner priorTape tape priorCode code large positive capped ok coords small j
  let i : ControlStage :=
    ⟨⟨n,W,R,previous,X,priorTape,priorCode,large,positive,capped,ok,coords,small⟩,
      layer,winner,tape,code,j⟩
  simpa [controlContext, TableStage.base, i, ← pow_mul, Nat.mul_comm W d] using run i

theorem rankBox_has_ranked_coordinates {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) :
    rankedCoordinates (rankBox a B) := by
  intro i
  exact ⟨endpoint_bound a (fun j => (B j).x) (i,false),
    endpoint_bound a (fun j => (B j).x) (i,true),
    endpoint_bound a (fun j => (B j).y) (i,false),
    endpoint_bound a (fun j => (B j).y) (i,true)⟩

theorem previous_table_card_bound {n : ℕ} (D : Descriptions n) (W : ℕ)
    (R : Fin n → Box ℕ) (w : Fin n → ℚ) (k : ℕ) :
    (table D W (graph R) w k).card ≤ (states D).card := by
  have sub : table D W (graph R) w k ⊆
      (states D).image (fun X => (X,solve D W (graph R) w X)) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,_,rfl⟩ := (table_spec D W (graph R) w k X Y).mp h
    exact Finset.mem_image_of_mem _ hx
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem table_stage_count_bound {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ) (large : 2 ≤ n) :
    tableStageCount (enumerate R W) ≤ n^(13*W+2) := by
  let A := n^(13*W)
  have stateBound : (states (enumerate R W)).card ≤ A := all_states_growth R large W
  have enough : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have rows : (∑ j ∈ Finset.range (n-1),
      ((states (enumerate R W)).filter fun X => X.card = j+1).card) ≤ (n-1)*A := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (n-1), A := by
        exact Finset.sum_le_sum fun _ _ => (Finset.card_filter_le _ _).trans stateBound
      _ = (n-1)*A := by simp
  unfold tableStageCount
  calc
    _ ≤ 1+n*A := Nat.add_le_add_left (rows.trans (Nat.mul_le_mul_right _ (by omega))) _
    _ ≤ (n+1)*A := by rw [Nat.succ_mul]; omega
    _ ≤ n^2*A := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^(13*W+2) := by rw [pow_add, mul_comm]

private structure MaskStage where
  n : ℕ
  ranked : Fin n → Box ℕ
  index : ℕ
  tape : T
  code : Rep (maskInput ranked index) tape
  large : 2 ≤ n
  boundedCoordinates : rankedCoordinates ranked
  boundedIndex : index < 2^n

private def maskBudget : Ctx MaskStage where
  base := MaskStage.n
  tape := fun _ => .z
  two := MaskStage.large
  fits := ⟨1,fun i => by simpa [size] using (show 1 ≤ i.n from by have := i.large; omega)⟩

private theorem mask_tape_bound : Bdd maskBudget.base (fun i => size i.tape) := by
  have nBound := bd_pow maskBudget 1
  have one := bd_const maskBudget 1
  have natLen := bd_add (bd_mul (bd_const maskBudget 2) nBound) one
  have rankLen := bd_add (bd_mul (bd_const maskBudget 16) nBound) (bd_const maskBudget 7)
  have listLen := bd_add one (bd_mul nBound (bd_add one rankLen))
  have counterLen := bd_add (bd_mul (bd_const maskBudget 4) nBound) (bd_const maskBudget 5)
  obtain ⟨k,hk⟩ := bd_add (bd_add one natLen) (bd_add (bd_add one listLen) counterLen)
  refine ⟨k,fun i => ?_⟩
  have listBound : len (List.ofFn i.ranked) ≤ 1+i.n*(1+(16*i.n+7)) := by
    have lengths := stage_list_bound (List.ofFn i.ranked) (m:=16*i.n+7) (fun j h => by
      obtain ⟨idx,rfl⟩ := List.mem_ofFn.mp h
      exact stage_box_bound i.boundedCoordinates idx)
    simpa only [List.length_ofFn] using lengths
  have counterBound : len (Bin.mk i.index) ≤ 4*i.n+5 :=
    (binary_power_size i.boundedIndex.le).trans (by omega)
  have bound := hk i
  simp only [maskBudget, pow_one] at bound ⊢
  rw [data_size i.code]
  apply le_trans _ bound
  simp only [maskInput,len_pair,len_nat]
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add_left listBound _) counterBound)

private def maskContext : Ctx MaskStage where
  base := MaskStage.n
  tape := MaskStage.tape
  two := MaskStage.large
  fits := mask_tape_bound

private theorem mask_stage_poly :
    Poly maskContext (fun i => maskOutput i.ranked i.index) := by
  have read : Poly maskContext (fun i => maskInput i.ranked i.index) := by
    apply poly_change (poly_tape maskContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact i.code
  have pn := poly_fst read
  have pr : Access maskContext MaskStage.ranked := poly_array (poly_fst (poly_snd read))
  have pm := poly_snd (poly_snd read)
  have candidate := poly_mask pn pm
  exact poly_pair (poly_bin_add pm (poly_bin_const maskContext 1))
    (poly_pair (poly_independent pr candidate) candidate)

/-- Decode and test one exhaustive-search mask without inspecting weights. -/
theorem rectangle_mask_stage_time :
    ∃ (p : Prog) (d : ℕ), ∀ {n : ℕ} (R : Fin n → Box ℕ) (m : ℕ) (tape : T),
      Rep (maskInput R m) tape → 2 ≤ n → rankedCoordinates R → m < 2^n →
      ∃ out, Rep (maskOutput R m) out ∧ Eval p tape out (n^d) := by
  obtain ⟨p,d,run⟩ := mask_stage_poly
  refine ⟨p,d,?_⟩
  intro n R m tape enc large coords below
  exact run ⟨n,R,m,tape,enc,large,coords,below⟩

private structure ChoiceStage where
  n : ℕ
  left : Family n
  right : Family n
  less : Bool
  equal : Bool
  tape : T
  code : Rep (choiceInput left right less equal) tape
  large : 2 ≤ n

private def choiceBudget : Ctx ChoiceStage where
  base := ChoiceStage.n
  tape := fun _ => .z
  two := ChoiceStage.large
  fits := ⟨1,fun i => by simpa [size] using (show 1 ≤ i.n from by have := i.large; omega)⟩

private theorem choice_tape_bound : Bdd choiceBudget.base (fun i => size i.tape) := by
  have nBound := bd_pow choiceBudget 1
  have one := bd_const choiceBudget 1
  have natLen := bd_add (bd_mul (bd_const choiceBudget 2) nBound) one
  have familyLen := bd_add one (bd_mul nBound (bd_add
    (bd_mul (bd_const choiceBudget 2) nBound) (bd_const choiceBudget 2)))
  have flagLen := bd_const choiceBudget 3
  obtain ⟨k,hk⟩ := bd_add (bd_add one natLen)
    (bd_add (bd_add one familyLen) (bd_add (bd_add one familyLen)
      (bd_add (bd_add one flagLen) flagLen)))
  refine ⟨k,fun i => ?_⟩
  have bound := hk i
  simp only [choiceBudget, pow_one] at bound ⊢
  rw [data_size i.code]
  apply le_trans _ bound
  simp only [choiceInput,len_pair,len_nat]
  exact Nat.add_le_add le_rfl (Nat.add_le_add
    (Nat.add_le_add_left (stage_family_bound i.left) _)
    (Nat.add_le_add (Nat.add_le_add_left (stage_family_bound i.right) _)
      (Nat.add_le_add (Nat.add_le_add_left (len_bool i.less) _) (len_bool i.equal))))

private def choiceContext : Ctx ChoiceStage where
  base := ChoiceStage.n
  tape := ChoiceStage.tape
  two := ChoiceStage.large
  fits := choice_tape_bound

private theorem choice_stage_poly :
    Poly choiceContext (fun i => choiceOutput i.left i.right i.less i.equal) := by
  have read : Poly choiceContext (fun i => choiceInput i.left i.right i.less i.equal) := by
    apply poly_change (poly_tape choiceContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact i.code
  have rest := poly_snd read
  have tail := poly_snd (poly_snd rest)
  exact poly_weight_choice (poly_fst rest) (poly_fst (poly_snd rest))
    (poly_fst tail) (poly_snd tail)

/-- Finish one selection using only the index families and the result
of comparing their weight sums. -/
theorem rectangle_choice_stage_time :
    ∃ (p : Prog) (d : ℕ), ∀ {n : ℕ} (A B : Family n) (lt eq : Bool) (tape : T),
      Rep (choiceInput A B lt eq) tape → 2 ≤ n →
      ∃ out, Rep (choiceOutput A B lt eq) out ∧ Eval p tape out (n^d) := by
  obtain ⟨p,d,run⟩ := choice_stage_poly
  refine ⟨p,d,?_⟩
  intro n A B lt eq tape enc large
  exact run ⟨n,A,B,lt,eq,tape,enc,large⟩

theorem weight_choice_eq {n : ℕ} (w : Fin n → ℚ) (A B : Family n) :
    choiceOutput A B (decide (weight w A < weight w B)) (decide (weight w A = weight w B)) =
      if key w A < key w B then B else A := by
  simp only [choiceOutput,key,decide_eq_true_eq,Prod.Lex.toLex_lt_toLex]

/-- Any duplicate-free candidate representation can be scanned. The
choice rule agrees with the table and each item is processed only once. -/
theorem represented_weight_scan {n : ℕ} (w : Fin n → ℚ) (F : Finset (Family n))
    {tape : T} (rep : Rep F tape) :
    ∃ l : List (Family n), seqCode l tape ∧ l.length = F.card ∧
      (Lax610153.WeightOperations.scan w l).1 = best w F ∧
      (Lax610153.WeightOperations.scan w l).2 ≤ (2*n+1)*F.card := by
  obtain ⟨l,nodup,mem,code⟩ := rep
  have set : l.toFinset = F := by
    ext x
    exact (List.mem_toFinset).trans (mem x)
  have lenEq : l.length = F.card := (List.toFinset_card_of_nodup nodup).symm.trans
    (congrArg Finset.card set)
  exact ⟨l,code,lenEq, (weight_scan_eq w l).trans (congrArg (best w) set),
    (weight_scan_bound w l).trans_eq (congrArg ((2*n+1)*·) lenEq)⟩

theorem rectangle_stage_row_exact {n : ℕ} (w : Fin n → ℚ) (W : ℕ)
    (R : Fin n → Box ℕ) (previous : Table n) (X : Family n) {tape : T}
    (enc : Rep (tableOutput W R previous X) tape) :
    ∃ (stateTape candidatesTape : T) (l : List (Family n)), tape = .p stateTape candidatesTape ∧
      Rep (states (enumerate R W)) stateTape ∧ seqCode l candidatesTape ∧
      l.length = (tableOutput W R previous X).2.card ∧
      (Lax610153.WeightOperations.scan w l).1 =
        entry (enumerate R W) W (graph R) w previous X ∧
      (Lax610153.WeightOperations.scan w l).2 ≤ (2*n+1)*(tableOutput W R previous X).2.card := by
  obtain ⟨stateTape,candidatesTape,stateCode,candidateCode,rfl⟩ := enc
  obtain ⟨l,code,lenEq,answer,bound⟩ :=
    represented_weight_scan w (tableOutput W R previous X).2 candidateCode
  exact ⟨stateTape,candidatesTape,l,rfl,stateCode,code,lenEq,answer,bound⟩

private theorem grid_coordinate_length {n : ℕ} {q : ℚ}
    (den : q.den = 1) (num : q.num.natAbs < 2*n) : len q ≤ 4*n+23 := by
  have power : 2*n ≤ 2^(n+1) := by
    rw [Nat.pow_succ, mul_comm (2^n)]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have sizeNum := binary_power_size (num.le.trans power)
  have sizeDen : len (Bin.mk q.den) ≤ 9 := by
    exact binary_power_size (n:=1) (by rw [den]; decide)
  have sizeSign := len_bool (decide (q.num < 0))
  change len (ratFields q) ≤ _
  simp only [ratFields,len_pair]
  omega

private theorem grid_box_length {n : ℕ} {B : Box ℚ} (ok : smallGridBox n B) :
    len B ≤ 16*n+95 := by
  have a := grid_coordinate_length ok.1.1 ok.1.2
  have b := grid_coordinate_length ok.2.1.1 ok.2.1.2
  have c := grid_coordinate_length ok.2.2.1.1 ok.2.2.1.2
  have d := grid_coordinate_length ok.2.2.2.1 ok.2.2.2.2
  change len (boxFields B) ≤ _
  simp only [boxFields,len_pair]
  omega

private structure RankStage where
  n : ℕ
  touch : Bool
  boxes : Fin n → Box ℚ
  tape : T
  code : Rep (rankInput touch boxes) tape
  large : 2 ≤ n
  grid : ∀ i, smallGridBox n (boxes i)

private def rankBudget : Ctx RankStage where
  base := RankStage.n
  tape := fun _ => .z
  two := RankStage.large
  fits := ⟨1,fun i => by simpa [size] using (show 1 ≤ i.n from by have := i.large; omega)⟩

private theorem rank_tape_bound : Bdd rankBudget.base (fun i => size i.tape) := by
  have nBound := bd_pow rankBudget 1
  have one := bd_const rankBudget 1
  have natLen := bd_add (bd_mul (bd_const rankBudget 2) nBound) one
  have boxLen := bd_add (bd_mul (bd_const rankBudget 16) nBound) (bd_const rankBudget 95)
  have listLen := bd_add one (bd_mul nBound (bd_add one boxLen))
  have flagLen := bd_const rankBudget 3
  obtain ⟨k,hk⟩ := bd_add (bd_add one natLen) (bd_add (bd_add one flagLen) listLen)
  refine ⟨k,fun i => ?_⟩
  have rowsBound : len (List.ofFn i.boxes) ≤ 1+i.n*(1+(16*i.n+95)) := by
    have lengths := stage_list_bound (List.ofFn i.boxes) (m:=16*i.n+95) (fun B mem => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      exact grid_box_length (i.grid j))
    simpa only [List.length_ofFn] using lengths
  have bound := hk i
  simp only [rankBudget, pow_one] at bound ⊢
  rw [data_size i.code]
  apply le_trans _ bound
  simp only [rankInput,len_pair,len_nat]
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add_left (len_bool i.touch) _) rowsBound)

private def rankContext : Ctx RankStage where
  base := RankStage.n
  tape := RankStage.tape
  two := RankStage.large
  fits := rank_tape_bound

/-- Rank tied endpoints from a tape containing only the grid boxes
and the contact convention. No weight or denominator clearing is used. -/
theorem rectangle_ranking_stage_time :
    ∃ (p : Prog) (d : ℕ), ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (tape : T),
      Rep (rankInput a B) tape → 2 ≤ n → (∀ i, smallGridBox n (B i)) →
      ∃ out, Rep (List.ofFn (rankBox a B)) out ∧ Eval p tape out (n^d) := by
  have read : Poly rankContext (fun i => rankInput i.touch i.boxes) := by
    apply poly_change (poly_tape rankContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact i.code
  have pn := poly_fst read
  have pa := poly_fst (poly_snd read)
  have rows : Access rankContext RankStage.boxes := poly_array (poly_snd (poly_snd read))
  obtain ⟨p,d,run⟩ := poly_tabulate (n := RankStage.n)
    (A := fun _ => Box ℕ) (f := fun i => rankBox i.touch i.boxes) pn
    (poly_rankBox (R := RankStage.boxes) pn pa rows)
  exact ⟨p,d,fun a B tape enc large grid => run ⟨_,a,B,tape,enc,large,grid⟩⟩

theorem table_choice_count_bound {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ)
    (T : Table n) (X : Family n) (large : 2 ≤ n) (properRows : ∀ i, proper (R i)) :
    (tableOutput W R T X).2.card ≤ n+n^(13*W) := by
  let D := enumerate R W
  have candidates : (generate D (states D).card W).card ≤ n^(13*W) :=
    candidates_bound R properRows large W _ W
  have family : X.card ≤ n := by simpa using Finset.card_le_univ X
  unfold tableOutput Lax610153.WeightOperations.candidates
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans family)
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans candidates))

/-- Reading the whole input tape and writing the whole output tape costs
at most twice the supplied binary execution allowance, at one bit per
step. This also covers copying each tape once at a stage boundary. -/
theorem stage_tape_read_write_bound {p : Prog} {input output : T} {ticks : ℕ}
    (run : Eval p input output ticks) : size input + size output ≤ 2*ticks := by
  have inputBound : size input ≤ ticks := by
    induction run <;> first | (simp only [size] at *; omega) | omega
  calc
    _ ≤ ticks+ticks := Nat.add_le_add inputBound (eval_size run)
    _ = _ := (Nat.two_mul _).symm

private theorem add_power_bounds {n a b e : ℕ} (large : 2 ≤ n)
    (ha : a ≤ e) (hb : b ≤ e) : n^a+n^b ≤ n^(e+1) := by
  have pos : 0 < n := by omega
  calc
    _ ≤ n^e+n^e := Nat.add_le_add (Nat.pow_le_pow_right pos ha) (Nat.pow_le_pow_right pos hb)
    _ = n^e*2 := (Nat.mul_two _).symm
    _ ≤ n^e*n := Nat.mul_le_mul_left _ large
    _ = _ := (pow_succ _ _).symm

/-- The total allowance for the four certified stages has exponent
linear in the dissection budget. Weight-sum additions and comparisons
have a separate count. -/
theorem rectangle_stage_allowance_bound {n : ℕ} (R : Fin n → Box ℕ)
    (W rankPower rowPower maskPower choicePower : ℕ) (large : 2 ≤ n) (positive : 0 < W) :
    stageAllowance R W rankPower rowPower maskPower choicePower ≤
      n^((rankPower+rowPower+maskPower+choicePower+33)*(W+1)) := by
  have pos : 0 < n := by omega
  unfold stageAllowance
  split
  · rename_i small
    have scans : 2^n ≤ n^W :=
      (Nat.pow_le_pow_left large n).trans (Nat.pow_le_pow_right pos (by omega))
    have steps := add_power_bounds large
      (show maskPower ≤ maskPower+choicePower by omega)
      (show choicePower ≤ maskPower+choicePower by omega)
    have run : 2^n*(n^maskPower+n^choicePower) ≤ n^(W+(maskPower+choicePower+1)) := by
      rw [pow_add]
      exact Nat.mul_le_mul scans steps
    refine (Nat.add_le_add_left run _).trans
      ((add_power_bounds large (e:=rankPower+W+(maskPower+choicePower+1))
        (by omega) (by omega)).trans (Nat.pow_le_pow_right pos ?_))
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have grow : W ≤ 33*W := by omega
    omega
  · have visits := table_stage_count_bound R W large
    have width : n+n^(13*W) ≤ n^(13*W+1) := by
      simpa only [pow_one] using
        (add_power_bounds large (a:=1) (b:=13*W) (e:=13*W) (by omega) le_rfl)
    have choiceCost : (n+n^(13*W))*n^choicePower ≤ n^(13*W+1+choicePower) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ width
    have hChoice : choicePower ≤ choicePower*W := Nat.le_mul_of_pos_right _ positive
    have row : n^(rowPower*W)+(n+n^(13*W))*n^choicePower ≤
        n^((rowPower+13+choicePower)*W+2) := by
      refine (Nat.add_le_add_left choiceCost _).trans
        (add_power_bounds large (e:=(rowPower+13+choicePower)*W+1) ?_ ?_)
      · simp only [Nat.add_mul]; omega
      · simp only [Nat.add_mul]; omega
    have run : tableStageCount (enumerate R W) *
        (n^(rowPower*W)+(n+n^(13*W))*n^choicePower) ≤
        n^((rowPower+26+choicePower)*W+4) := by
      have bounded := Nat.mul_le_mul visits row
      rw [← pow_add] at bounded
      exact bounded.trans_eq (congrArg (fun e => n^e) (by simp only [Nat.add_mul]; omega))
    refine (Nat.add_le_add_left run _).trans
      ((add_power_bounds large (e:=rankPower+((rowPower+26+choicePower)*W+4))
        (by omega) (by omega)).trans (Nat.pow_le_pow_right pos ?_))
    simp only [Nat.mul_succ, Nat.add_mul]
    omega

/-- One control call per layer and at most one update per visited row
incurs a polynomial allowance independent of the weights. -/
theorem rectangle_control_allowance_bound {n : ℕ} (R : Fin n → Box ℕ)
    (W controlPower : ℕ) (large : 2 ≤ n) :
    ((n-1)+tableStageCount (enumerate R W))*n^(controlPower*W) ≤
      n^((13+controlPower)*W+3) := by
  have visits := table_stage_count_bound R W large
  have layers : n-1 ≤ n^1 := by simp
  have calls : (n-1)+tableStageCount (enumerate R W) ≤ n^(13*W+3) :=
    (Nat.add_le_add layers visits).trans (add_power_bounds large
      (a:=1) (b:=13*W+2) (e:=13*W+2) (by omega) le_rfl)
  refine (Nat.mul_le_mul_right _ calls).trans_eq ?_
  rw [← pow_add]
  congr 1
  simp only [Nat.add_mul]
  omega

end Lax610153Proofs
