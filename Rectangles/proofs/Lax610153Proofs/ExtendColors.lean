import Lax610153.GridIndex
import Lax610153Proofs.GridFlux

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex
variable {α : Type} {G : α → α → Prop} {fixed : α → Prop} {label c d : α → Color}

theorem near_symm {x y : Color} (h : near x y) : near y x :=
  h.elim (fun e => Or.inl e.symm) (fun t => Or.inr t.symm)

theorem jump_swap (x y : Color) : jump x y = -jump y x := by
  revert x y
  unfold jump
  decide

/-- Three mutually adjacent colors on the four-cycle have zero
circulation. This is the local short-arc calculation. -/
theorem jump_triangle (x y z : Color) :
    near x y → near y z → near x z → jump x y + jump y z = jump x z := by
  revert x y z
  unfold near jump
  decide

private theorem contact_eq (sym : ∀ x y, G x y → G y x) {x y : α}
    (e : G x y) (fx : ¬fixed x) (fy : ¬fixed y) :
    contact G fixed x = contact G fixed y := by
  have step {a b : α} (g : G a b) (fa : ¬fixed a) (fb : ¬fixed b) {p : α}
      (h : contact G fixed b p) : contact G fixed a p := by
    obtain ⟨yes,v,path,last⟩ := h
    exact ⟨yes,v,.head ⟨g,fa,fb⟩ path,last⟩
  exact funext fun _ => propext ⟨step (sym _ _ e) fy fx,step e fx fy⟩

private theorem direct_contact {x p : α} (e : G x p) (f : fixed p) : contact G fixed x p :=
  ⟨f,x,.refl,e⟩

private theorem free_const (h : compatible G fixed label c) {x y : α}
    (walk : freeSteps G fixed x y) : c x = c y := by
  induction walk with
  | refl => rfl
  | tail _ step ih => exact ih.trans ((h.2 _ _ step.1).2 step.2.1 step.2.2)

private theorem endpoint_near (h : compatible G fixed label c) {x p : α}
    (hit : contact G fixed x p) : near (label p) (c x) := by
  obtain ⟨yes,y,path,last⟩ := hit
  rw [← h.1 p yes, free_const h path]
  exact near_symm (h.2 _ _ last).1

private noncomputable def colorOf (f : α → Prop) (label : α → Color) : Color :=
  if h : ∃ p, f p then label h.choose else 0

/-- In the absence of a separated pair, color each free component by
one of its contacts, choosing zero only when there is no contact. -/
theorem extend_colors (sym : ∀ x y, G x y → G y x)
    (short : ∀ p q, joined G fixed p q → near (label p) (label q)) :
    ∃ c, compatible G fixed label c := by
  let v := fun x => colorOf (contact G fixed x) label
  let c := fun x => if fixed x then label x else v x
  have mix {x y : α} (e : G x y) (fx : ¬fixed x) (fy : fixed y) : near (v x) (label y) := by
    have yes := direct_contact e fy
    have ne : ∃ p, contact G fixed x p := ⟨y,yes⟩
    simp only [v,colorOf,dif_pos ne]
    exact short _ _ (.inr ⟨x,fx,ne.choose_spec,yes⟩)
  refine ⟨c,fun x hx => if_pos hx,?_⟩
  intro x y e
  by_cases fx : fixed x
  · refine ⟨?_,fun h => (h fx).elim⟩
    by_cases fy : fixed y
    · simpa [c,fx,fy] using short x y (.inl ⟨fx,fy,e⟩)
    · simpa [c,fx,fy] using near_symm (mix (sym _ _ e) fy fx)
  by_cases fy : fixed y
  · exact ⟨by simpa [c,fx,fy] using mix e fx fy,fun _ h => (h fy).elim⟩
  have same : c x = c y := by simp [c,fx,fy,v,contact_eq sym e fx fy]
  exact ⟨.inl same,fun _ _ => same⟩

private noncomputable def correction (x : α) (fixed : α → Prop) (G : α → α → Prop)
    (label c d : α → Color) : ℤ :=
  if fixed x then 0 else
    jump (colorOf (contact G fixed x) label) (c x) -
      jump (colorOf (contact G fixed x) label) (d x)

theorem change_of_colors (sym : ∀ x y, G x y → G y x)
    (short : ∀ p q, joined G fixed p q → near (label p) (label q))
    (hc : compatible G fixed label c) (hd : compatible G fixed label d) :
    ∃ φ : α → ℤ, ∀ x y, G x y → jump (c x) (c y) - jump (d x) (d y) = φ y - φ x := by
  let φ := fun x => correction x fixed G label c d
  have mix {x y : α} (e : G x y) (fx : fixed x) (fy : ¬fixed y) :
      jump (c x) (c y) - jump (d x) (d y) = φ y - φ x := by
    have hit := direct_contact (sym _ _ e) fx
    have ne : ∃ q, contact G fixed y q := ⟨x,hit⟩
    have prox := short _ _ (.inr ⟨y,fy,ne.choose_spec,hit⟩)
    have ac := jump_triangle _ _ _ prox (endpoint_near hc hit) (endpoint_near hc ne.choose_spec)
    have ad := jump_triangle _ _ _ prox (endpoint_near hd hit) (endpoint_near hd ne.choose_spec)
    simp only [φ,correction,fx,fy,if_pos,if_neg,not_false_eq_true,colorOf,dif_pos ne,
      hc.1 x fx,hd.1 x fx]
    omega
  refine ⟨φ,?_⟩
  intro x y e
  by_cases fx : fixed x
  · by_cases fy : fixed y
    · simp [φ,correction,fx,fy,hc.1 x fx,hc.1 y fy,hd.1 x fx,hd.1 y fy]
    · exact mix e fx fy
  by_cases fy : fixed y
  · have rev := mix (sym _ _ e) fy fx
    rw [jump_swap (c x),jump_swap (d x)]
    omega
  have a := (hc.2 x y e).2 fx fy
  have b := (hd.2 x y e).2 fx fy
  have zero (x : Color) : jump x x = 0 := by have := jump_swap x x; omega
  simp [φ,correction,fx,fy,contact_eq sym e fx fy,a,b,zero]

end Lax610153Proofs
