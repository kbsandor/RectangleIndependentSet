import Lax610153.PlaneNet
import Lax610153.Detours

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.CellGrid Lax610153.LinkChains Lax610153.PlaneNet

private def coordinate (v : Bool) (p : Site) : ℤ := if v then p.2 else p.1
private def fixedCoordinate (v : Bool) (p : Site) : ℤ := if v then p.1 else p.2
private def rowSite (v : Bool) (k j : ℤ) : Site := if v then (k,j) else (j,k)

private theorem rowSite_eq {v : Bool} {k j : ℤ} {p : Site} :
    p = rowSite v k j ↔ fixedCoordinate v p = k ∧ coordinate v p = j := by
  cases v
  · exact ⟨fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩,
      fun h => Prod.ext h.2 h.1⟩
  · exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩

private def straight (v : Bool) (k a b : ℤ) : Net :=
  fun p q => fixedCoordinate v p = k ∧ fixedCoordinate v q = k ∧
    coordinate v p ∈ Set.Icc a b ∧ coordinate v q ∈ Set.Icc a b ∧
    (coordinate v p + 1 = coordinate v q ∨ coordinate v q + 1 = coordinate v p)

private theorem straight_drawing (v : Bool) (k a b : ℤ) : Drawing (straight v k a b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p q ⟨pFix,qFix,pIn,qIn,h⟩
    exact ⟨qFix,pFix,qIn,pIn,h.symm⟩
  · rintro p q ⟨pFix,qFix,_,_,h⟩
    rcases v with _ | _ <;>
      rcases h with e | e
    · exact Or.inl (Prod.ext e (pFix.trans qFix.symm))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext e (qFix.trans pFix.symm))))
    · exact Or.inr (Or.inl (Prod.ext (pFix.trans qFix.symm) e))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext (qFix.trans pFix.symm) e)))
  · apply ((Finset.Icc a b).finite_toSet.image (rowSite v k)).subset
    intro p hp
    obtain ⟨q,pFix,_,pIn,_,_⟩ := hp
    exact ⟨coordinate v p, Finset.mem_Icc.mpr pIn, (rowSite_eq.mpr ⟨pFix,rfl⟩).symm⟩

private theorem straight_forward {v : Bool} {k a b : ℤ} {p q : Site}
    (fixed : fixedCoordinate v q = fixedCoordinate v p) (move : coordinate v q = coordinate v p + 1) :
    straight v k a b p q ↔ fixedCoordinate v p = k ∧ a ≤ coordinate v p ∧ coordinate v p < b := by
  constructor
  · rintro ⟨atRow,_,hp,hq,_⟩
    exact ⟨atRow,hp.1,by have top := hq.2; rw [move] at top; omega⟩
  · rintro ⟨atRow,lo,hi⟩
    refine ⟨atRow, fixed.trans atRow, ⟨lo,hi.le⟩, ?_, Or.inl move.symm⟩
    rw [move]
    exact ⟨by omega,by omega⟩

private theorem straight_backward {v : Bool} {k a b : ℤ} {p q : Site}
    (fixed : fixedCoordinate v q = fixedCoordinate v p) (move : coordinate v q = coordinate v p - 1) :
    straight v k a b p q ↔ fixedCoordinate v p = k ∧ a < coordinate v p ∧ coordinate v p ≤ b := by
  simp only [straight, fixed, move, Set.mem_Icc]
  omega

private theorem straight_perp {v : Bool} {k a b : ℤ} {p q : Site}
    (same : coordinate v q = coordinate v p) : ¬ straight v k a b p q := by
  rintro ⟨_,_,_,_,h | h⟩ <;> rw [same] at h <;> omega

private theorem straight_endpoints {a b k j c : ℤ} (ab : a < b) :
    ((c = k ∧ a ≤ j ∧ j < b) ↔ (c = k ∧ a < j ∧ j ≤ b)) ↔
      ¬(c = k ∧ j = a) ∧ ¬(c = k ∧ j = b) := by
  by_cases fixed : c = k
  · simp only [fixed, true_and]
    omega
  · simp [fixed]

private theorem straight_even {v : Bool} {k a b : ℤ} (ab : a < b) (p : Site) :
    evenAt (straight v k a b) p ↔ p ≠ rowSite v k a ∧ p ≠ rowSite v k b := by
  cases v
  · have he := straight_forward (v := false) (k := k) (a := a) (b := b) (p := p) (q := east p) rfl rfl
    have hw := straight_backward (v := false) (k := k) (a := a) (b := b) (p := p) (q := west p) rfl rfl
    have hn := straight_perp (v := false) (k := k) (a := a) (b := b) (p := p) (q := north p) rfl
    have hs := straight_perp (v := false) (k := k) (a := a) (b := b) (p := p) (q := south p) rfl
    simpa [evenAt, he, hw, hn, hs, ne_eq, rowSite_eq, coordinate, fixedCoordinate] using
      (straight_endpoints (k := k) (j := p.1) (c := p.2) ab)
  · have he := straight_perp (v := true) (k := k) (a := a) (b := b) (p := p) (q := east p) rfl
    have hw := straight_perp (v := true) (k := k) (a := a) (b := b) (p := p) (q := west p) rfl
    have hn := straight_forward (v := true) (k := k) (a := a) (b := b) (p := p) (q := north p) rfl rfl
    have hs := straight_backward (v := true) (k := k) (a := a) (b := b) (p := p) (q := south p) rfl rfl
    simpa [evenAt, he, hw, hn, hs, ne_eq, rowSite_eq, coordinate, fixedCoordinate] using
      (straight_endpoints (k := k) (j := p.2) (c := p.1) ab)

private theorem grid_interval_cover {F : ℤ → ℝ} {a b : ℤ}
    (ab : a < b) {z : ℝ} (hz : z ∈ Set.Icc (F a) (F b)) :
    ∃ i : ℤ, a ≤ i ∧ i+1 ≤ b ∧ z ∈ Set.Icc (F i) (F (i+1)) := by
  classical
  let I := (Finset.Icc a (b-1)).filter fun i => F i ≤ z
  have nonempty : I.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,hz.1⟩⟩
  let i := I.max' nonempty
  obtain ⟨bounds,low⟩ := Finset.mem_filter.mp (I.max'_mem nonempty)
  obtain ⟨iLow,iHigh⟩ := Finset.mem_Icc.mp bounds
  refine ⟨i,iLow,by omega,low,?_⟩
  by_contra! tooHigh
  by_cases endIndex : i+1 = b
  · exact (by simpa only [endIndex] using tooHigh : F b < z).not_ge hz.2
  · have later : i+1 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,tooHigh.le⟩
    have := I.le_max' (i+1) later
    change i+1 ≤ i at this
    omega

private theorem scalar_grid_edge {F : ℤ → ℝ} (hf : StrictMono F) {a b i j : ℤ}
    (hi : i ∈ Set.Icc a b) (hj : j ∈ Set.Icc a b) :
    Set.uIcc (F i) (F j) ⊆ Set.Icc (F a) (F b) := by
  intro z hz
  exact ⟨(le_min (hf.monotone hi.1) (hf.monotone hj.1)).trans hz.1,
    hz.2.trans (max_le (hf.monotone hi.2) (hf.monotone hj.2))⟩

private theorem straight_line {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (v : Bool) (k : ℤ) {a b : ℤ} (ab : a < b) :
    lines f g (straight v k a b) =
      Set.uIcc (node f g (rowSite v k a)) (node f g (rowSite v k b)) := by
  ext z
  cases v
  · simp only [rowSite, Bool.false_eq_true, if_false, node, Set.uIcc_prod_eq, Set.uIcc_self,
      Set.uIcc_of_le (hf.monotone ab.le), Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,q,⟨pFix,qFix,pIn,qIn,_⟩,onEdge⟩
      rw [Set.uIcc_prod_eq] at onEdge
      have side : z.2 = g k := by simpa [node, show p.2 = k from pFix, show q.2 = k from qFix] using onEdge.2
      exact ⟨scalar_grid_edge hf pIn qIn onEdge.1,side⟩
    · rintro ⟨hz,side⟩
      obtain ⟨i,ai,ib,near⟩ := grid_interval_cover ab hz
      have finish : i ≤ b := by omega
      have start : a ≤ i+1 := by omega
      refine ⟨(i,k),(i+1,k),⟨rfl,rfl,⟨ai,finish⟩,⟨start,ib⟩,Or.inl rfl⟩,?_⟩
      rw [Set.uIcc_prod_eq]
      exact ⟨by simpa [node, Set.uIcc_of_le (hf.monotone (by omega : i ≤ i+1))] using near,
        by simpa [node] using side⟩
  · simp only [rowSite, if_true, node, Set.uIcc_prod_eq, Set.uIcc_self,
      Set.uIcc_of_le (hg.monotone ab.le), Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p,q,⟨pFix,qFix,pIn,qIn,_⟩,onEdge⟩
      rw [Set.uIcc_prod_eq] at onEdge
      have side : z.1 = f k := by simpa [node, show p.1 = k from pFix, show q.1 = k from qFix] using onEdge.1
      exact ⟨side,scalar_grid_edge hg pIn qIn onEdge.2⟩
    · rintro ⟨side,hz⟩
      obtain ⟨i,ai,ib,near⟩ := grid_interval_cover ab hz
      have finish : i ≤ b := by omega
      have start : a ≤ i+1 := by omega
      refine ⟨(k,i),(k,i+1),⟨rfl,rfl,⟨ai,finish⟩,⟨start,ib⟩,Or.inl rfl⟩,?_⟩
      rw [Set.uIcc_prod_eq]
      exact ⟨by simpa [node] using side,
        by simpa [node, Set.uIcc_of_le (hg.monotone (by omega : i ≤ i+1))] using near⟩

private theorem node_injective {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    Function.Injective (node f g) :=
  fun _ _ eq => Prod.ext (hf.injective (congrArg Prod.fst eq)) (hg.injective (congrArg Prod.snd eq))

private theorem straight_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (v : Bool) (k a b : ℤ) (diff : a ≠ b) :
    ∃ H : Net, Drawing H ∧
      lines f g H = Set.uIcc (node f g (rowSite v k a)) (node f g (rowSite v k b)) ∧
      ∀ p, evenAt H p ↔ node f g p ≠ node f g (rowSite v k a) ∧ node f g p ≠ node f g (rowSite v k b) := by
  have inj := node_injective hf hg
  rcases lt_or_gt_of_ne diff with ab | ba
  · refine ⟨straight v k a b, straight_drawing v k a b, straight_line hf hg v k ab, fun p => ?_⟩
    simpa only [inj.ne_iff] using straight_even (v := v) (k := k) ab p
  · refine ⟨straight v k b a, straight_drawing v k b a, ?_, fun p => ?_⟩
    · rw [straight_line hf hg v k ba, Set.uIcc_comm]
    · simpa only [inj.ne_iff, and_comm] using straight_even (v := v) (k := k) ba p

private theorem link_net {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} (axis : aligned (node f g p) (node f g q)) (diff : node f g p ≠ node f g q) :
    ∃ H : Net, Drawing H ∧ lines f g H = Set.uIcc (node f g p) (node f g q) ∧
      ∀ u, evenAt H u ↔ node f g u ≠ node f g p ∧ node f g u ≠ node f g q := by
  obtain ⟨px,py⟩ := p
  obtain ⟨qx,qy⟩ := q
  rcases axis with aligned | aligned
  · have eq : px = qx := hf.injective aligned
    subst qx
    exact straight_ends hf hg true px py qy (fun eq => diff (by rw [eq]))
  · have eq : py = qy := hg.injective aligned
    subst qy
    exact straight_ends hf hg false py px qx (fun eq => diff (by rw [eq]))

private theorem merge_drawing {H K : Net} (h : Drawing H) (k : Drawing K) :
    Drawing (fun p q => H p q ∨ K p q) := by
  refine ⟨?_,?_,(h.fin.union k.fin).subset ?_⟩
  · intro p q edge
    exact edge.imp h.sym k.sym
  · intro p q edge
    exact edge.elim h.unit k.unit
  · intro p hp
    obtain ⟨q,edge⟩ := hp
    exact edge.imp (fun e => ⟨q,e⟩) (fun e => ⟨q,e⟩)

private theorem merge_lines {f g : ℤ → ℝ} {H K : Net} :
    lines f g (fun p q => H p q ∨ K p q) = lines f g H ∪ lines f g K := by
  ext z
  constructor
  · rintro ⟨p,q,h | k,whereOn⟩
    · exact Or.inl ⟨p,q,h,whereOn⟩
    · exact Or.inr ⟨p,q,k,whereOn⟩
  · rintro (⟨p,q,h,whereOn⟩ | ⟨p,q,k,whereOn⟩)
    · exact ⟨p,q,Or.inl h,whereOn⟩
    · exact ⟨p,q,Or.inr k,whereOn⟩

private theorem iff_union_parity {a b c d : Prop} (left : ¬ (a ∧ c)) (right : ¬ (b ∧ d)) :
    (((a ∨ c) ↔ (b ∨ d)) ↔ ((a ↔ b) ↔ (c ↔ d))) := by
  tauto

private theorem parity_swap {a b c d : Prop} :
    ((a ↔ b) ↔ (c ↔ d)) ↔ ((a ↔ c) ↔ (b ↔ d)) := by
  tauto

private theorem merge_even {H K : Net} (apart : ∀ p q, ¬(H p q ∧ K p q)) (p : Site) :
    evenAt (fun p q => H p q ∨ K p q) p ↔ (evenAt H p ↔ evenAt K p) := by
  unfold evenAt
  exact (iff_congr (iff_union_parity (apart p (east p)) (apart p (west p)))
    (iff_union_parity (apart p (north p)) (apart p (south p)))).trans parity_swap

private theorem no_returns {x : ℕ → Point} {l j : ℕ}
    (simple : simpleChain l x) (pos : 0 < j) (hj : j ≤ l) : x 0 ≠ x j := by
  intro eq
  by_cases first : j = 1
  · subst j
    exact simple.1 0 (by omega) eq
  · have far : 0 < j-1 := by omega
    have finish : x 0 ∈ Set.uIcc (x (j-1)) (x (j-1+1)) := by
      rw [show j-1+1 = j by omega,eq]
      exact Set.right_mem_uIcc
    have adjacent := (simple.2 0 (j-1) far (by omega) _ Set.left_mem_uIcc finish)
    have : j = 2 := by omega
    subst j
    exact simple.1 0 (by omega) adjacent.2

private theorem trace_extend {n : ℕ} {x : ℕ → Point} :
    trace (n+1) x = trace n x ∪ Set.uIcc (x n) (x (n+1)) := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    by_cases last : i = n
    · subst i
      exact Or.inr hz
    · exact Or.inl ⟨i,by omega,hz⟩
  · rintro (⟨i,hi,hz⟩ | hz)
    · exact ⟨i,by omega,hz⟩
    · exact ⟨n,Nat.lt_succ_self _,hz⟩

private theorem simple_prefix {n : ℕ} {x : ℕ → Point} (simple : simpleChain (n+1) x) :
    simpleChain n x :=
  ⟨fun i hi => simple.1 i (by omega), fun i j hij hj => simple.2 i j hij (by omega)⟩

/-- Subdivide each link of a simple open axis chain into unit grid edges.
Only the two endpoints have odd incidence in the drawing. -/
theorem arc_net {f g : ℤ → ℝ} {l : ℕ} {x : ℕ → Point} (hf : StrictMono f) (hg : StrictMono g)
    (axis : axisChain Set.univ l x) (simp : simpleChain l x) (diff : x 0 ≠ x l)
    (sites : ∀ i ≤ l, ∃ p, node f g p = x i) :
    ∃ H : Net, Drawing H ∧ lines f g H = trace l x ∧
      ∀ p, evenAt H p ↔ node f g p ≠ x 0 ∧ node f g p ≠ x l := by
  induction l with
  | zero => exact (diff rfl).elim
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    obtain ⟨a,ha⟩ := sites n hn.le
    obtain ⟨b,hb⟩ := sites (n+1) le_rfl
    have alignedLink : aligned (node f g a) (node f g b) := by rw [ha,hb]; exact (axis n hn).1
    have nontrivial : node f g a ≠ node f g b := by rw [ha,hb]; exact simp.1 n hn
    obtain ⟨K,kDraw,kLines,kParity⟩ := link_net hf hg alignedLink nontrivial
    rw [ha,hb] at kLines
    simp only [ha,hb] at kParity
    by_cases empty : n = 0
    · subst n
      refine ⟨K,kDraw,?_,kParity⟩
      rw [kLines, trace_extend]
      have nil : trace 0 x = ∅ := by ext z; simp [trace]
      rw [nil, Set.empty_union]
    have oldDiff := no_returns simp (Nat.pos_of_ne_zero empty) hn.le
    obtain ⟨H,hDraw,hLines,hParity⟩ := ih (fun i hi => axis i (by omega)) (simple_prefix simp)
      oldDiff (fun i hi => sites i (by omega))
    have inter {z : Point} (h : z ∈ lines f g H) (k : z ∈ lines f g K) : z = x n := by
      rw [hLines] at h
      rw [kLines] at k
      obtain ⟨i,hi,onI⟩ := h
      exact (simp.2 i n hi hn z onI k).2
    have apart (p q : Site) : ¬(H p q ∧ K p q) := by
      rintro ⟨h,k⟩
      have start : node f g p = x n := inter ⟨p,q,h,Set.left_mem_uIcc⟩ ⟨p,q,k,Set.left_mem_uIcc⟩
      have finish : node f g q = x n := inter ⟨p,q,h,Set.right_mem_uIcc⟩ ⟨p,q,k,Set.right_mem_uIcc⟩
      have eq := node_injective hf hg (start.trans finish.symm)
      subst q
      have unit := hDraw.unit h
      rcases unit with e | e | e | e
      · have bad : p.1 + 1 = p.1 := congrArg Prod.fst e
        omega
      · have bad : p.2 + 1 = p.2 := congrArg Prod.snd e
        omega
      · have bad : p.1 + 1 = p.1 := congrArg Prod.fst e
        omega
      · have bad : p.2 + 1 = p.2 := congrArg Prod.snd e
        omega
    refine ⟨(fun p q => H p q ∨ K p q), merge_drawing hDraw kDraw, ?_, ?_⟩
    · rw [merge_lines,hLines,kLines,trace_extend]
    · intro p
      rw [merge_even apart, hParity, kParity]
      by_cases shared : node f g p = x n
      · simp [shared, oldDiff.symm, simp.1 n hn]
      · have separate : ¬(node f g p = x 0 ∧ node f g p = x (n+1)) :=
          fun h => diff (h.1.symm.trans h.2)
        tauto

end Lax610153Proofs
