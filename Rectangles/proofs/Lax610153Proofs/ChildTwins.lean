import Lax610153.Refinement
import Lax610153Proofs.ChildBanks
import Lax610153Proofs.PairingTheorem
import Lax610153Proofs.FitCuts
import Lax610153Proofs.ArmCoordinates

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Groups Lax610153.Arms
open Lax610153.Panels Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Copies Lax610153.Slices Lax610153.Subdivision Lax610153.Refinement

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N} {H : Entry → Set ℝ}

theorem child_reads {C : Set Cell} {i : Rod} {w : Stroke} (hc : C ∈ G.U)
    (hw : w ∈ (G.part C).arms) (hi : i ∈ N.P (G.host C))
    (lab : i.label = w.tip.rod.label) :
    G.clockAt (C, i) w.tip.rod.bar.level = (G.part C).m.time w := by
  have hosted := ((G.ready C hc).assigned hw).1
  have dir := (held_base (G.parent C hc) hosted hi lab).1
  change (G.part C).m.readPort i w.tip.rod.bar.level = (G.part C).m.time w
  cases (G.part C).m with
  | flat => rfl
  | bent o a l r f =>
    simp only [Motion.readPort, Motion.time, clock, ← dir, Bool.not_not, baseCoord]

private theorem child_arm_bank {C : Set Cell} {w : Stroke} {i : Rod}
    (hc : C ∈ G.U) (hw : w ∈ (G.part C).arms) (im : i ∈ N.M)
    (lab : i.label = w.tip.rod.label) :
    i ∈ G.ports C ∧ physical (C, i) = (i, w.tip.high) := by
  have parent := G.parent C hc
  obtain ⟨hE, hM, x, base, held⟩ := ((G.ready C hc).assigned hw).1
  obtain ⟨j, hj, same, _, bank⟩ := support_physical N.plan N.til hE hM base parent held
  have eq := N.plan.spines.labels im (N.til.portData _ parent j hj).1 (lab.trans same.symm)
  subst j
  have port : i ∈ G.ports C := ⟨hj, w, hw, lab⟩
  exact ⟨port, (child_bank hc port).trans bank⟩

theorem child_twins (h : BaseIntervals G H) {J : Entry × Entry → Set ℝ}
    (incl : ∀ z ∈ meetings G H, paired G z ⊆ J z) :
    ∀ C ∈ G.U, ∀ K ∈ G.U, ∀ w ∈ (G.part C).arms, ∀ u ∈ (G.part K).arms,
      w.tip.rod = u.tip.rod → w.tip.high = true → u.tip.high = false →
      ∀ i ∈ N.M, i ∉ A.M → i.label = w.tip.rod.label →
      i ∈ G.ports C ∧ i ∈ G.ports K ∧ graphOf (meetings G H) J G.clockAt G.clockAt
        ((C, i), (G.part C).m.time w) ((K, i), (G.part K).m.time u) := by
  intro C hc K hk w hw u hu rod high low i im fresh lab
  have labU : i.label = u.tip.rod.label := lab.trans (congrArg Rod.label rod)
  obtain ⟨portC, bankC⟩ := child_arm_bank hc hw im lab
  obtain ⟨portK, bankK⟩ := child_arm_bank hk hu im labU
  have entryC : (C, i) ∈ entries G.U G.ports := ⟨hc, portC⟩
  have entryK : (K, i) ∈ entries G.U G.ports := ⟨hk, portK⟩
  have level : w.tip.rod.bar.level = u.tip.rod.bar.level :=
    congrArg (fun r => r.bar.level) rod
  have inC : w.tip.rod.bar.level ∈ H (C, i) :=
    (h.bounds _ entryC).1.1 ⟨w, ⟨hw, lab⟩, rfl⟩
  have inK : u.tip.rod.bar.level ∈ H (K, i) :=
    (h.bounds _ entryK).1.1 ⟨u, ⟨hu, labU⟩, rfl⟩
  let z : Entry × Entry := ((C, i), (K, i))
  have meet : z ∈ meetings G H := ⟨entryC, entryK, rfl, fresh,
    (congrArg Prod.snd bankC).trans high, (congrArg Prod.snd bankK).trans low,
    w.tip.rod.bar.level, inC, level.symm ▸ inK⟩
  have site : w.tip.rod.bar.level ∈ paired G z := ⟨w, hw, u, hu, rod, high, low, lab, rfl⟩
  exact ⟨portC, portK, meet, w.tip.rod.bar.level, incl z meet site,
    child_reads hc hw portC.1 lab, level.symm ▸ child_reads hk hu portK.1 labU⟩

end Lax610153Proofs
