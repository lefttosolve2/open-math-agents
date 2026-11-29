-- Appended to a checked source only for an explicit local library export.
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some output ← IO.getEnv "OMA_LIBRARY_REPORT"
    | throwError "missing lemma library report destination"
  let mut rows := #[]
  for (name, info) in env.constants.map₂.toList do
    let .thmInfo thm := info | continue
    if name.isInternalDetail || isPrivateName name then continue
    let some location ← findDeclarationRanges? name | continue
    let axioms ← collectAxioms name
    unless axioms.all (fun ax => #[`propext, `Classical.choice, `Quot.sound].contains ax) do
      continue
    let mut dependencies := #[]
    for dep in info.getUsedConstantsAsSet.toList do
      if !dep.isInternalDetail && !isPrivateName dep && (env.find? dep).any (·.isTheorem) then
        dependencies := dependencies.push dep.toString
    let statement ← Meta.ppExpr thm.type
    rows := rows.push (name, Json.mkObj [
      ("name", toJson name.toString), ("statement", toJson statement.pretty),
      ("line", toJson location.selectionRange.pos.line),
      ("axioms", toJson ((axioms.map Name.toString).qsort (· < ·))),
      ("directTheorems", toJson (dependencies.qsort (· < ·)))])
  let ordered := (rows.qsort fun a b => Name.lt a.1 b.1).map Prod.snd
  IO.FS.writeFile output (Json.arr ordered).compress
