import Lax610153Proofs.CellLinked
import Mathlib.Topology.Order.Monotone

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open scoped Classical

private theorem first_ordered {P : Region} (closed : IsClosed P) {f : ℝ → Point}
    (cont : Continuous f) {a b : ℝ} (start : f a ∈ P)
    (hit : ∃ y ∈ Set.Icc a b, f y ∉ P) :
    ∃ z ∈ Set.Icc a b, f z ∈ frontier P ∧ ∀ y ∈ Set.Icc a z, f y ∈ P := by
  let E := {y ∈ Set.Icc a b | f y ∉ P}
  let z := sInf E
  have ne : E.Nonempty := hit
  have bounded : BddBelow E := ⟨a,fun _ hy => hy.1.1⟩
  obtain ⟨y,hy⟩ := hit
  have az : a ≤ z := le_csInf ne fun _ hy => hy.1.1
  have zb : z ≤ b := (csInf_le bounded hy).trans hy.1.2
  have out : f z ∉ interior P := by
    have avoid : E ⊆ f ⁻¹' (interior P)ᶜ :=
      fun _ hy h => hy.2 (interior_subset h)
    exact closure_minimal avoid (isOpen_interior.isClosed_compl.preimage cont)
      (csInf_mem_closure ne bounded)
  have before {t : ℝ} (atA : a ≤ t) (atZ : t < z) : f t ∈ P := by
    by_contra outside
    have bad : t ∈ E := ⟨⟨atA,atZ.le.trans zb⟩,outside⟩
    exact atZ.not_ge (csInf_le bounded bad)
  have on : f z ∈ P := by
    rcases az.eq_or_lt with eq | lt
    · exact eq ▸ start
    have cover : Set.Ioo a z ⊆ f ⁻¹' P := fun _ ht => before ht.1.le ht.2
    have mem : z ∈ closure (Set.Ioo a z) := by
      rw [closure_Ioo lt.ne]
      exact ⟨az,le_rfl⟩
    exact closure_minimal cover (closed.preimage cont) mem
  refine ⟨z,⟨az,zb⟩,⟨subset_closure on,out⟩,fun t ht => ?_⟩
  rcases ht.2.eq_or_lt with rfl | h
  · exact on
  · exact before ht.1 h

private theorem first_unordered {P : Region} (closed : IsClosed P) {f : ℝ → Point}
    (cont : Continuous f) {a b : ℝ} (start : f a ∈ P)
    (hit : ∃ y ∈ Set.uIcc a b, f y ∉ P) :
    ∃ z ∈ Set.uIcc a b, f z ∈ frontier P ∧ ∀ y ∈ Set.uIcc a z, f y ∈ P := by
  by_cases order : a ≤ b
  · rw [Set.uIcc_of_le order] at hit ⊢
    obtain ⟨z,hz,on,before⟩ := first_ordered closed cont start hit
    exact ⟨z,hz,on,by rwa [Set.uIcc_of_le hz.1]⟩
  have ba := (lt_of_not_ge order).le
  let g : ℝ → Point := fun y => f (-y)
  have negative : ∃ y ∈ Set.Icc (-a) (-b), g y ∉ P := by
    obtain ⟨y,hy,out⟩ := hit
    rw [Set.uIcc_of_ge ba] at hy
    exact ⟨-y,⟨neg_le_neg hy.2,neg_le_neg hy.1⟩,by simpa [g]⟩
  have begin : g (-a) ∈ P := by simpa [g] using start
  obtain ⟨z,hz,on,before⟩ := first_ordered closed (cont.comp continuous_neg) begin negative
  have hza : -z ≤ a := neg_le.mp hz.1
  rw [Set.uIcc_of_ge ba]
  refine ⟨-z,⟨le_neg.mp hz.2,hza⟩,by simpa [g] using on,?_⟩
  rw [Set.uIcc_of_ge hza]
  intro y hy
  simpa [g] using before (-y) ⟨neg_le_neg hy.2,neg_le.mpr hy.1⟩

private def axisLine (v : Bool) (h t : ℝ) : Point := if v then (h,t) else (t,h)

private theorem axis_cont (v : Bool) (h : ℝ) : Continuous (axisLine v h) := by
  unfold axisLine
  split <;> fun_prop

private theorem axis_interval (v : Bool) (h a b : ℝ) :
    Set.uIcc (axisLine v h a) (axisLine v h b) = axisLine v h '' Set.uIcc a b := by
  wlog hab : a ≤ b generalizing a b
  · rw [Set.uIcc_comm a b, Set.uIcc_comm (axisLine v h a)]
    exact this b a (lt_of_not_ge hab).le
  have axisLe : axisLine v h a ≤ axisLine v h b := by
    cases v
    · exact ⟨hab,le_rfl⟩
    · exact ⟨le_rfl,hab⟩
  rw [Set.uIcc_of_le axisLe, Set.uIcc_of_le hab]
  ext ⟨x,y⟩
  cases v
  · change ((a ≤ x ∧ h ≤ y) ∧ (x ≤ b ∧ y ≤ h)) ↔
      (∃ z ∈ Set.Icc a b, (z,h) = (x,y))
    constructor
    · rintro ⟨⟨ax,hy⟩,⟨xb,yh⟩⟩
      exact ⟨x,⟨ax,xb⟩,Prod.ext rfl (le_antisymm hy yh)⟩
    · rintro ⟨z,hz,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨hz.1,le_rfl⟩,⟨hz.2,le_rfl⟩⟩
  · change ((h ≤ x ∧ a ≤ y) ∧ (x ≤ h ∧ y ≤ b)) ↔
      (∃ z ∈ Set.Icc a b, (h,z) = (x,y))
    constructor
    · rintro ⟨⟨hx,ay⟩,⟨xh,yb⟩⟩
      exact ⟨y,⟨ay,yb⟩,Prod.ext (le_antisymm hx xh) rfl⟩
    · rintro ⟨z,hz,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨le_rfl,hz.1⟩,⟨le_rfl,hz.2⟩⟩

private theorem first_on_link {P : Region} (closed : IsClosed P) (v : Bool) (h : ℝ)
    {a b : ℝ} (begin : axisLine v h a ∈ P)
    (bad : ¬ Set.uIcc (axisLine v h a) (axisLine v h b) ⊆ P) :
    ∃ z ∈ Set.uIcc a b, axisLine v h z ∈ frontier P ∧
      Set.uIcc (axisLine v h a) (axisLine v h z) ⊆ P := by
  rw [axis_interval] at bad
  obtain ⟨x,⟨y,hy,rfl⟩,out⟩ := Set.not_subset.mp bad
  obtain ⟨z,hz,front,sub⟩ := first_unordered closed (axis_cont v h) begin ⟨y,hy,out⟩
  refine ⟨z,hz,front,?_⟩
  rw [axis_interval]
  rintro _ ⟨y,hy,rfl⟩
  exact sub y hy

private theorem box_links {Q : Box ℝ} {x y : Point} (hx : x ∈ boxSet Q) (hy : y ∈ boxSet Q) :
    Set.uIcc x y ⊆ boxSet Q := by
  have eq : boxSet Q = Set.Icc (Q.x.lo,Q.y.lo) (Q.x.hi,Q.y.hi) := by
    ext z
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,
      fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩
  rw [eq] at hx hy ⊢
  exact Set.uIcc_subset_Icc hx hy

/-- Follow an L-shaped route within the shell box and stop at the first
contact with the closed region's boundary. Either link may degenerate. -/
theorem shell_approach {P : Region} {Q : Box ℝ} (reg : IsRegion P)
    (contact : (boxSet Q ∩ frontier P).Nonempty) {p : Point} (hp : p ∈ P ∩ boxSet Q) :
    ∃ m q : Point, q ∈ frontier P ∧ q ∈ boxSet Q ∧
      (p.1 = m.1 ∨ p.2 = m.2) ∧ (m.1 = q.1 ∨ m.2 = q.2) ∧
      Set.uIcc p m ⊆ P ∩ boxSet Q ∧ Set.uIcc m q ⊆ P ∩ boxSet Q := by
  obtain ⟨q,hQ,hq⟩ := contact
  have closed := region_isClosed reg
  let h := axisLine false p.2
  let v := axisLine true q.1
  have startH : h p.1 = p := rfl
  have endV : v q.2 = q := rfl
  have hbox : h q.1 ∈ boxSet Q := ⟨hQ.1,hp.2.2⟩
  have vbox : v p.2 ∈ boxSet Q := hbox
  have firstBox : Set.uIcc p (h q.1) ⊆ boxSet Q := box_links hp.2 hbox
  have lastBox : Set.uIcc (v p.2) q ⊆ boxSet Q := box_links vbox hQ
  by_cases horizontal : Set.uIcc p (h q.1) ⊆ P
  · have mP : v p.2 ∈ P := horizontal Set.right_mem_uIcc
    have first := Set.subset_inter horizontal firstBox
    by_cases vertical : Set.uIcc (v p.2) q ⊆ P
    · exact ⟨v p.2,q,hq,hQ,Or.inr rfl,Or.inl rfl,first,Set.subset_inter vertical lastBox⟩
    · have bad : ¬ Set.uIcc (v p.2) (v q.2) ⊆ P := vertical
      obtain ⟨y,hy,on,sub⟩ := first_on_link closed true q.1 mP bad
      have inQ : v y ∈ boxSet Q := lastBox (by
        rw [← endV, axis_interval]
        exact ⟨y,hy,rfl⟩)
      exact ⟨v p.2,v y,on,inQ,Or.inr rfl,Or.inl rfl,first,
        Set.subset_inter sub (box_links vbox inQ)⟩
  · have begin : h p.1 ∈ P := hp.1
    have bad : ¬ Set.uIcc (h p.1) (h q.1) ⊆ P := horizontal
    obtain ⟨x,hx,on,sub⟩ := first_on_link closed false p.2 begin bad
    have inQ : h x ∈ boxSet Q := firstBox (by
      rw [← startH, axis_interval]
      exact ⟨x,hx,rfl⟩)
    have stay : Set.uIcc p p ⊆ P ∩ boxSet Q := by simpa using hp
    exact ⟨p,h x,on,inQ,Or.inl rfl,Or.inr rfl,stay,Set.subset_inter sub (box_links hp.2 inQ)⟩

end Lax610153Proofs
