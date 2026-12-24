import Lax610153.Orientation

namespace Lax610153Proofs
open Lax610153.Patterns Lax610153.Shapes Lax610153.Sweeps Lax610153.Transfer
open Lax610153.Slices Lax610153.Orientation

private theorem before_event (f : ℝ ≃o ℝ) (v d : Bool) (x y : ℝ) :
    before d (event f v x) (event f v y) ↔ before d x y := by
  cases v <;> cases d
  · exact f.symm.lt_iff_lt
  · exact f.symm.lt_iff_lt
  · rfl
  · rfl

theorem clock_sign (m : Motion) (e : Entry) (x y : ℝ) :
    before (sense m e) (m.readPort e.2 x) (m.readPort e.2 y) ↔
      before (ccw e.2.bar.vertical (physical e).2) x y := by
  let d := ccw e.2.bar.vertical (physical e).2
  cases m with
  | flat =>
    change before (true == d) x y ↔ before d x y
    cases d <;> rfl
  | bent o a l r f =>
    let v := !e.2.bar.vertical
    let flip := sign a v
    let u := coord o v
    change before (flip == d) (event f v (rel u flip x)) (event f v (rel u flip y)) ↔ before d x y
    rw [before_event]
    cases flip <;> cases d <;> simp [before, rel]

end Lax610153Proofs
