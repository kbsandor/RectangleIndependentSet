import Lax610153Proofs.WholeBlocks
import Lax610153Proofs.PartialBlocks

namespace Lax610153Proofs
open Lax610153.Returns
variable {h : ℝ ≃o ℝ} {z x : ℝ} {s : ℕ}
open Lax610153.Trimming
variable {I J : Set ℝ} {n : ℝ → ℤ} {r : Fin s} {y : ℝ}

/-- Between a point and its image, including both ends, there
are at most two consecutive interval indices. -/
theorem bracket_names (num : Numbering h n) (m : h x ≠ x)
    (between : (x ≤ y ∧ y ≤ h x) ∨ (h x ≤ y ∧ y ≤ x)) :
    component h x = component h y ∧ n x ≤ n y ∧ n y ≤ n x + 1 := by
  have cur := component_self.mpr m
  have nxt := component_next m
  have mid : y ∈ component h x := by
    rcases between with a|a
    · exact (component_order h x).out cur nxt a
    · exact (component_order h x).out nxt cur a
  refine ⟨component_same mid,?_⟩
  obtain ⟨_,_,K,o,read⟩ := num.intervals x m
  have a := (read x cur _).mpr rfl
  have b := (read y mid _).mpr rfl
  have c := (read _ nxt _).mpr (num.next x m)
  rcases between with p|p
  · have := orbit_order o a b c p.1 p.2
    omega
  · have := orbit_order o c b a p.1 p.2
    omega

theorem outside_image_bound (num : Numbering h n) (I side : Set ℝ)
    (which : side = beforeAll (h '' I) ∨ side = afterAll (h '' I)) :
    (label h n '' (I ∩ side)).Finite ∧ (label h n '' (I ∩ side)).ncard ≤ 2 := by
  apply count_labels (k := 2) (fun i => ⟨(i%2).toNat,by omega⟩)
  rintro x ⟨hx,l⟩ y ⟨hy,u⟩ le eq
  have same : (n x % 2).toNat = (n y % 2).toNat := congrArg Fin.val eq
  rcases which with rfl|rfl
  · have lt : y < h x := u (h x) ⟨x,hx,rfl⟩
    obtain ⟨e,a,b⟩ := bracket_names num (le.trans_lt lt).ne' (Or.inl ⟨le,lt.le⟩)
    exact Prod.ext e (show n x = n y by omega)
  · have lt : h y < x := l (h y) ⟨y,hy,rfl⟩
    obtain ⟨e,a,b⟩ := bracket_names num (lt.trans_le le).ne (Or.inr ⟨lt.le,le⟩)
    exact Prod.ext e.symm (show n x = n y by omega)

/-- The discarded coordinates meet at most two partial blocks and
two further pairs of moving intervals, even for open or degenerate I. -/
theorem remainder_count (num : Numbering h n) (hs : 0 < s) (r : Fin s) (hi : I.OrdConnected) :
    let E := I \ whole h n r I
    (∀ x ∈ E, h x ≠ x) ∧ (label h n '' E).Finite ∧ (label h n '' E).ncard ≤ 2*s + 4 := by
  intro E
  refine ⟨fun x hx f => hx.2 (fixed_in_whole n r hx.1 f),?_⟩
  let J := I ∩ h '' I
  obtain ⟨fa,ca⟩ := partial_blocks_bound num hs r J _ (Or.inl rfl)
  obtain ⟨fb,cb⟩ := partial_blocks_bound num hs r J _ (Or.inr rfl)
  obtain ⟨fc,cc⟩ := outside_image_bound num I _ (Or.inl rfl)
  obtain ⟨fd,cd⟩ := outside_image_bound num I _ (Or.inr rfl)
  have all := (fa.union fb).union (fc.union fd)
  have sub := Set.image_mono (f := label h n) (remainder_parts h n r hi)
  simp only [Set.image_union] at sub
  refine ⟨all.subset sub,(Set.ncard_le_ncard sub all).trans ?_⟩
  apply (Set.ncard_union_le _ _).trans
  apply (Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)).trans
  exact (Nat.add_le_add (Nat.add_le_add ca cb) (Nat.add_le_add cc cd)).trans (by omega)

/-- The bound applies to a succession of returns whose arrivals
lie outside the stored interval. -/
theorem remainder_visits (num : Numbering h n) (hs : 0 < s) (r : Fin s) (hi : I.OrdConnected)
    (a : ℕ → ℝ) (k : ℕ) (go : ∀ i, i+1 < k → a (i+1) = h (a i))
    (inRest : ∀ i < k, a i ∈ I \ whole h n r I) :
    k ≤ 2*s + 4 := by
  obtain ⟨move,fin,bound⟩ := remainder_count num hs r hi
  have count (i : ℕ) (lt : i < k) : n (a i) = n (a 0) + i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := inRest i (by omega)
      rw [go i lt,num.next _ (move _ prev),ih (by omega)]
      omega
  have mem (i : Fin k) (_ : i ∈ (Set.univ : Set (Fin k))) :
      label h n (a i.val) ∈ label h n '' (I \ whole h n r I) :=
    ⟨_,inRest i.val i.isLt,rfl⟩
  have inj : Set.InjOn (fun i : Fin k => label h n (a i.val)) Set.univ := by
    intro i _ j _ eq
    have e : n (a i.val) = n (a j.val) := congrArg Prod.snd eq
    rw [count _ i.isLt,count _ j.isLt] at e
    exact Fin.ext (by omega)
  simpa using (Set.ncard_le_ncard_of_injOn _ mem inj fin).trans bound

end Lax610153Proofs
