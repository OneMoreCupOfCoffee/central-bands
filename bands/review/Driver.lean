import Lean4Lean.Replay
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let count ← Lean4Lean.Replay.replayFromFresh `Seal false false (some `Review.certified)
  if count == 0 then throw <| IO.userError "no declarations checked"
  IO.println s!"Review.certified, fresh replay, {count} additions"
