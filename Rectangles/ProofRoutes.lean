import Lax610153Proofs.RectangleTheorems
import Lean.Util.FoldConsts

open Lean

private def localProof (n : Name) : Bool :=
  (`Lax610153Proofs).isPrefixOf n || (`_private.Lax610153Proofs).isPrefixOf n

private partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if !localProof n || (← get).contains n then return
  modify fun s => s.insert n
  if let some decl := env.find? n then
    for child in decl.getUsedConstantsAsSet do
      visit env child

open Lax610153Proofs
#print axioms MateRound.next_stage
#print axioms MateRound.can_contract
#print axioms MateRound.mate_update
#print axioms fast_history
#print axioms joining_versions
#print axioms fast_segment_bound
#print axioms segment_dissection_lemma
#print axioms rectangle_dissection
#print axioms rectangle_approximation
#print axioms rectangle_stage_programs
#print axioms faster_rectangle_time_of_valid

#eval show CoreM Unit from do
  let env ← getEnv
  let required := [``finite_block_shift, ``finite_cut_numbering, ``finite_return_subdivision,
      ``random_mate, ``mate_rounds, ``MateTiling.mate_tiling, ``MateRound.stored_guard,
      ``MateCycleWalk.cycle_walk_bound, ``MateRound.next_stage, ``MateRound.can_contract,
      ``MateRound.iterate_stages, ``MateRound.cyclic_step_budget, ``MateRound.stage_loss,
      ``MateRound.mate_update, ``mate_actual_losses, ``frozen_invariant, ``linear_update,
      ``next_sheet, ``MateRound.neutral_accept, ``MateRound.choose_neutral_versions,
      ``fast_history, ``joining_row_history, ``joining_new_links, ``joining_versions]
  let obsolete := [`Lax610153Proofs.priority_loss, `Lax610153Proofs.window_choices,
      `Lax610153Proofs.version_cost, `Lax610153Proofs.actual_losses,
      `Lax610153Proofs.choose_versions, `Lax610153Proofs.active_pack,
      `Lax610153Proofs.mixed_update, `Lax610153Proofs.pack_cycles,
      `Lax610153Proofs.rejoin_packed]
  for root in [``joining_versions, ``fast_segment_bound, ``segment_dissection_lemma, ``rectangle_dissection,
      ``rectangle_approximation, ``rectangle_stage_programs, ``faster_rectangle_time_of_valid] do
    let (_, deps) := (visit env root).run {}
    let check := if root == ``joining_versions then required else
      required ++ [``pairing_selection, ``combine_cuts_across_scales, ``fast_segment_bound]
    let missing := check.filter fun n => !deps.contains n
    let prior := obsolete.filter fun n => deps.contains n
    IO.println s!"{root} required {check.length - missing.length}/{check.length}, missing {missing}, legacy {prior}"
    unless missing.isEmpty && prior.isEmpty do
      throwError "Unexpected proof dependencies in {root}"

