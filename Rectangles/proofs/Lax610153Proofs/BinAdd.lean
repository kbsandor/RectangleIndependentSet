import Lax610153Proofs.BinBits
import Lax610153Proofs.MagnitudeCount
import Lax610153Proofs.ListMachine

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength

private theorem loop_by_step {I X : Type} [Data X] [Width X] [Sized X] {c : Ctx I}
    (s : I → ℕ → X) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (times : Bdd c.base n) (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (body : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ}, Ext c d r →
      Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => decide (u j < n (r j))) ∧ Poly d (fun j => s (r j) (u j+1))) :
    Poly c (fun i => s i (n i)) := by
  apply poly_loop s n init times fits
  intro J d r u ext hu current
  obtain ⟨go,next⟩ := body ext current
  apply poly_change (poly_pair go (poly_if go next current))
  intro j t rep
  by_cases step : u j < n (r j)
  · simpa only [if_pos step, min_eq_left (Nat.succ_le_of_lt step)] using rep
  · have last : u j = n (r j) := le_antisymm (hu j) (Nat.le_of_not_gt step)
    have stopped : min (u j+1) (n (r j)) = u j :=
      (min_eq_right (by omega)).trans last.symm
    simpa only [if_neg step, stopped] using rep

private def digitValue (b : Bool) : ℕ := if b then 1 else 0

private theorem digit_le (b : Bool) : digitValue b ≤ 1 := by cases b <;> decide

private def radixStep (n : ℕ) (b : Bool) : ℕ := 2*n + digitValue b

private theorem push_len (n : ℕ) (b : Bool) :
    len (Bin.mk (radixStep n b)) ≤ len (Bin.mk n) + 4 := by
  change size (binary (radixStep n b)) ≤ size (binary n) + 4
  by_cases zero : radixStep n b = 0
  · conv_lhs => rw [binary]
    simp only [dif_pos zero, size]
    omega
  · have half : radixStep n b / 2 = n := by
      have bound := digit_le b
      unfold radixStep
      omega
    conv_lhs => rw [binary]
    simp only [dif_neg zero, size, half]
    have bound := flag_size (decide (radixStep n b % 2 = 1))
    omega

private abbrev ReadState := Bin × List Bool

private def readValue (s : ReadState) : ℕ :=
  s.2.foldl radixStep s.1.val

private def pushDigit (v : Bin) (b : Bool) : Bin :=
  Bin.mk (radixStep v.val b)

private theorem fold_digits_size (l : List Bool) (v : Bin) :
    len (l.foldl pushDigit v) ≤ len v + 4*l.length := by
  induction l generalizing v with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, List.length_cons]
    have rest := ih (pushDigit v b)
    have one : len (pushDigit v b) ≤ len v+4 := by
      cases v
      exact push_len _ _
    omega

private theorem fold_digits_value (l : List Bool) (v : Bin) :
    l.foldl pushDigit v = Bin.mk (l.foldl radixStep v.val) := by
  induction l generalizing v with
  | nil => cases v; rfl
  | cons b bs ih => exact ih (pushDigit v b)

private theorem poly_read_value {I : Type} {c : Ctx I} {s : I → ReadState}
    (h : Poly c s) : Poly c (fun i => Bin.mk (readValue (s i))) := by
  have init := poly_fst h
  have ls := poly_snd h
  have times : Bdd c.base (fun i => (s i).2.length) :=
    bd_mono (poly_len ls) (fun i => list_length_le_len (s i).2)
  obtain ⟨k, space⟩ := bd_add (poly_len init) (bd_mul (bd_const c 4) times)
  have folded := poly_fold (fun _ => pushDigit) ls init ⟨k, fun i ys pref => ?_⟩ ?_
  · exact poly_congr folded (fun i => fold_digits_value (s i).2 (s i).1)
  · exact (fold_digits_size ys (s i).1).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 pref.length_le) _).trans (space i))
  · intro J d r v b _ _ hv hb
    exact poly_bin_push (a := fun j => (v j).val) hv hb

private theorem poly_switch {I X : Type} [Data X] {c : Ctx I} {b : I → Bool}
    {x y : I → X} (test : Poly c b) (yes : Poly c x) (no : Poly c y) :
    Poly c (fun i => if b i then x i else y i) :=
  poly_if (p := fun i => b i = true) (by simpa using test) yes no

private theorem poly_map_three {I : Type} {c : Ctx I} {b d e : I → Bool}
    (f : Bool → Bool → Bool → Bool) (hb : Poly c b) (hd : Poly c d) (he : Poly c e) :
    Poly c (fun i => f (b i) (d i) (e i)) := by
  let row (x y : Bool) := poly_switch he (poly_bool c (f x y true)) (poly_bool c (f x y false))
  have table := poly_switch hb (poly_switch hd (row true true) (row true false))
    (poly_switch hd (row false true) (row false false))
  apply poly_change table
  intro i t rep
  cases h₁ : b i <;> cases h₂ : d i <;> cases h₃ : e i <;>
    simpa only [h₁,h₂,h₃,Bool.false_eq_true,if_false,if_true] using rep

private def columnValue (x y carry : Bool) : ℕ := digitValue x + digitValue y + digitValue carry
private def outputDigit (x y carry : Bool) : Bool := decide (columnValue x y carry % 2 = 1)
private def outputCarry (x y carry : Bool) : Bool := decide (2 ≤ columnValue x y carry)

private theorem column_split (x y carry : Bool) :
    2*digitValue (outputCarry x y carry) + digitValue (outputDigit x y carry) =
      columnValue x y carry := by
  cases x <;> cases y <;> cases carry <;> decide

private theorem number_split (a : ℕ) : 2*(a/2) + digitValue (decide (a%2=1)) = a := by
  unfold digitValue
  by_cases bit : a%2=1 <;> simp only [decide_eq_true_eq, bit, if_true, if_false] <;> omega

private abbrev ScanState := Bin × (Bin × (Bool × List Bool))

private def scanStep (s : ScanState) : ScanState :=
  let a := s.1.val
  let b := s.2.1.val
  let x := decide (a%2=1)
  let y := decide (b%2=1)
  let carry := s.2.2.1
  (Bin.mk (a/2),(Bin.mk (b/2),(outputCarry x y carry,outputDigit x y carry :: s.2.2.2)))

private def scanState (a b : ℕ) : ℕ → ScanState
  | 0 => (Bin.mk a,(Bin.mk b,(false,[])))
  | k+1 => scanStep (scanState a b k)

private theorem scan_tails (a b k : ℕ) :
    (scanState a b k).1.val = a/(2^k) ∧ (scanState a b k).2.1.val = b/(2^k) := by
  induction k with
  | zero => simp [scanState]
  | succ k ih => simp [scanState, scanStep, ih.1, ih.2, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem scan_digits_length (a b k : ℕ) :
    (scanState a b k).2.2.2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scanState, scanStep, ih]

private def scanLimit (a b : ℕ) : ℕ :=
  if max a b = 0 then 0 else Nat.log 2 (max a b) + 1

private theorem scan_live (a b k : ℕ) :
    k < scanLimit a b ↔ a/2^k ≠ 0 ∨ b/2^k ≠ 0 := by
  have tail (x : ℕ) : x/2^k ≠ 0 ↔ 2^k ≤ x := by
    rw [ne_eq, Nat.div_eq_zero_iff]
    simp
  rw [tail, tail, ← le_max_iff]
  by_cases zero : max a b = 0
  · simp [scanLimit, zero]
  · rw [scanLimit,if_neg zero,Nat.lt_succ_iff,Nat.le_log_iff_pow_le (by decide) zero]

private theorem scan_steps_le (a b : ℕ) :
    scanLimit a b ≤ (Nat.log 2 a+1)+(Nat.log 2 b+1) := by
  unfold scanLimit
  rcases le_total a b with ab | ba
  · rw [max_eq_right ab]
    split <;> omega
  · rw [max_eq_left ba]
    split <;> omega

private theorem digit_stack_size (bs : List Bool) : len bs ≤ 4*bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [len_list_cons, List.length_cons]
    have bit := flag_size b
    change len b ≤ 3 at bit
    omega

private theorem scan_size (a b k : ℕ) :
    len (scanState a b k) ≤ 4*(Nat.log 2 a+1)+4*(Nat.log 2 b+1)+4*k+9 := by
  let s := scanState a b k
  have first : s.1.val ≤ a := (scan_tails a b k).1.le.trans (Nat.div_le_self _ _)
  have second : s.2.1.val ≤ b := (scan_tails a b k).2.le.trans (Nat.div_le_self _ _)
  have l₁ := (binary_size s.1.val).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.log_mono_right first) 1)) 1)
  have l₂ := (binary_size s.2.1.val).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.log_mono_right second) 1)) 1)
  have carry := flag_size s.2.2.1
  have digits := (digit_stack_size s.2.2.2)
  change len s.2.2.2 ≤ 4*(scanState a b k).2.2.2.length+1 at digits
  rw [scan_digits_length] at digits
  change 1 + size (binary s.1.val) + (1 + size (binary s.2.1.val) +
    (1 + size (flag s.2.2.1) + len s.2.2.2)) ≤ _
  omega

private def scannedValue (s : ScanState) : ℕ :=
  readValue (Bin.mk (s.1.val+s.2.1.val+digitValue s.2.2.1),s.2.2.2)

private theorem scan_step_value (s : ScanState) : scannedValue (scanStep s) = scannedValue s := by
  simp only [scannedValue, scanStep, readValue, List.foldl_cons]
  congr 1
  unfold radixStep
  have left := number_split s.1.val
  have right := number_split s.2.1.val
  have carry := column_split (decide (s.1.val%2=1)) (decide (s.2.1.val%2=1)) s.2.2.1
  unfold columnValue at carry
  omega

private theorem scan_value (a b k : ℕ) : scannedValue (scanState a b k) = a+b := by
  induction k with
  | zero => simp [scanState,scannedValue,readValue,digitValue]
  | succ k ih => exact (scan_step_value _).trans ih

private theorem poly_scan_step {I : Type} {c : Ctx I} {s : I → ScanState}
    (h : Poly c s) : Poly c (fun i => scanStep (s i)) := by
  have left := poly_fst h
  have right := poly_fst (poly_snd h)
  have shiftA := poly_bin_tail (a := fun i => (s i).1.val) left
  have shiftB := poly_bin_tail (a := fun i => (s i).2.1.val) right
  have lowA := poly_bin_bit (a := fun i => (s i).1.val) left
  have lowB := poly_bin_bit (a := fun i => (s i).2.1.val) right
  have carry := poly_fst (poly_snd (poly_snd h))
  have digits := poly_snd (poly_snd (poly_snd h))
  have bit := poly_map_three outputDigit lowA lowB carry
  have nextCarry := poly_map_three outputCarry lowA lowB carry
  exact poly_pair shiftA (poly_pair shiftB (poly_pair nextCarry (poly_cons bit digits)))

/-- Ripple-carry addition on variable-length binary magnitudes. The first
loop collects digits from low to high and the second reconstructs the
canonical binary code from the resulting stack. -/
theorem poly_bin_add {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => Bin.mk (a i + b i)) := by
  let n := fun i => scanLimit (a i) (b i)
  have bound {x : I → ℕ} (p : Poly c (fun i => Bin.mk (x i))) :
      Bdd c.base (fun i => Nat.log 2 (x i)+1) := poly_nat_bound (poly_bin_count p)
  have times : Bdd c.base n := bd_mono (bd_add (bound h) (bound k))
    (fun i => scan_steps_le (a i) (b i))
  have init : Poly c (fun i => scanState (a i) (b i) 0) :=
    poly_pair h (poly_pair k (poly_pair (poly_bool c false) (poly_nil c)))
  have four := bd_const c 4
  have space := bd_add (bd_add (bd_add (bd_mul four (bound h))
    (bd_mul four (bound k))) (bd_mul four times)) (bd_const c 9)
  obtain ⟨e,space⟩ := space
  have final : Poly c (fun i => scanState (a i) (b i) (n i)) := by
    refine loop_by_step (fun i => scanState (a i) (b i)) n init times ⟨e,?_⟩ ?_
    · intro i j hj
      have fit := scan_size (a i) (b i) j
      have enough := Nat.mul_le_mul_left 4 hj
      exact fit.trans ((Nat.add_le_add_right (Nat.add_le_add_left enough _) 9).trans (space i))
    · intro J d r u _ state
      refine ⟨?_,poly_scan_step state⟩
      have zeroA := poly_bin_is_zero
        (a := fun j => (scanState (a (r j)) (b (r j)) (u j)).1.val) (poly_fst state)
      have zeroB := poly_bin_is_zero
        (a := fun j => (scanState (a (r j)) (b (r j)) (u j)).2.1.val)
        (poly_fst (poly_snd state))
      apply poly_change (poly_not (poly_and zeroA zeroB))
      intro j t rep
      obtain ⟨left,right⟩ := scan_tails (a (r j)) (b (r j)) (u j)
      have eq : (¬ ((scanState (a (r j)) (b (r j)) (u j)).1.val = 0 ∧
          (scanState (a (r j)) (b (r j)) (u j)).2.1.val = 0)) ↔ u j < n (r j) := by
        rw [left,right,scan_live]
        tauto
      simpa only [eq] using rep
  let s := fun i => scanState (a i) (b i) (n i)
  have carry := poly_fst (poly_snd (poly_snd final))
  have digits := poly_snd (poly_snd (poly_snd final))
  have initialValue := poly_bin_push (poly_bin_const c 0) carry
  apply poly_change (poly_read_value (poly_pair initialValue digits))
  intro i t rep
  have lastA : (s i).1.val = 0 := by
    rw [show (s i).1.val = a i/(2^(n i)) from (scan_tails _ _ _).1]
    by_contra absent
    exact (Nat.lt_irrefl _) ((scan_live (a i) (b i) (n i)).mpr (Or.inl absent))
  have lastB : (s i).2.1.val = 0 := by
    rw [show (s i).2.1.val = b i/(2^(n i)) from (scan_tails _ _ _).2]
    by_contra absent
    exact (Nat.lt_irrefl _) ((scan_live (a i) (b i) (n i)).mpr (Or.inr absent))
  have total : readValue (Bin.mk (digitValue (s i).2.2.1),(s i).2.2.2) = a i + b i := by
    have correct : scannedValue (s i) = a i+b i := scan_value _ _ _
    simpa only [scannedValue,lastA,lastB,zero_add] using correct
  simp only [Nat.mul_zero, Nat.zero_add] at rep
  change Rep (Bin.mk (readValue (Bin.mk (digitValue (s i).2.2.1),(s i).2.2.2))) t at rep
  rwa [total] at rep

end Lax610153Proofs
