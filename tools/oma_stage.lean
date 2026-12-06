/- Stage the merged library closure with the same header parser as Lean itself. -/
import Lean.Elab.Import
import Std.Data.HashMap
import Std.Data.HashSet

open Lean System

abbrev ModuleIndex := Std.HashMap String (Option FilePath)

private def readGit (root : FilePath) (args : Array String) : IO String := do
  let output ← IO.Process.output { cmd := "git", args, cwd := some root }
  unless output.exitCode == 0 do
    throw (IO.userError output.stderr)
  return output.stdout

private def indexLibrary (root : FilePath) (directory modulePrefix : String) (revision : Option String) :
    IO ModuleIndex := do
  let paths ← if let some tree := revision then do
    let listing ← readGit root #["ls-tree", "-z", "--name-only", tree, "--", directory ++ "/"]
    pure (listing.splitOn (String.singleton (Char.ofNat 0))).toArray
  else
    pure ((← (root / directory).readDir).map fun entry => entry.path.toString)
  let mut index : ModuleIndex := {}
  for path in paths do
    let some name := (FilePath.mk path).fileName | continue
    if name.startsWith "." || !name.endsWith ".lean" then
      continue
    let stem := (name.dropEnd 5).toString
    let key := modulePrefix ++ stem.map (fun c => if c.isAlphanum then c else '_')
    -- Let the original Bash glob decide which source wins on a collision.
    index := index.insert key (if index.contains key then none else some (FilePath.mk path))
  return index

private def mergedLibrary (name : Name) : Option (String × String × String × String) :=
  match name with
  | .str (.str .anonymous "OMAStatements") module => some ("OMAStatements", "statements", "S_", module)
  | .str (.str .anonymous "OMAReductions") module => some ("OMAReductions", "reductions", "R_", module)
  | _ => none

private def stageClosure (root : FilePath) (entry : Name) (revision : Option String) (sourcesOnly := false) : IO Unit := do
  unless (mergedLibrary entry).isSome do
    throw (IO.userError s!"Unknown merged library module {entry}")
  let mut pending := #[entry]
  let mut visited : Std.HashSet Name := {}
  let mut indexes : Std.HashMap String ModuleIndex := {}
  let mut files : Array (FilePath × ByteArray) := #[]
  let mut i := 0
  while i < pending.size do
    let name := pending[i]!
    i := i + 1
    if visited.contains name then continue
    visited := visited.insert name
    let some (library, directory, modulePrefix, key) := mergedLibrary name | continue
    let index ← match indexes[library]? with
      | some index => pure index
      | none => indexLibrary root directory modulePrefix revision
    indexes := indexes.insert library index
    let some (some source) := index[key]?
      | throw (IO.userError s!"No unique merged source for {name}")
    let sourcePath := if revision.isSome then root / source else source
    -- Reuse an exact source already materialized for lint when available.
    if let some tree := revision then
      unless ← sourcePath.pathExists do
        let _ ← readGit root #["--literal-pathspecs", "restore", "--ignore-skip-worktree-bits",
                              "--source=" ++ tree, "--worktree", "--", source.toString]
    let bytes ← IO.FS.readBinFile sourcePath
    let some content := String.fromUTF8? bytes
      | throw (IO.userError s!"Invalid UTF-8 in {source}")
    let (imports, _, messages) ← Elab.parseImports content (some source.toString)
    if messages.hasErrors then
      throw (IO.userError s!"Could not parse imports in {source}")
    for imported in imports do
      if (mergedLibrary imported.module).isSome then
        pending := pending.push imported.module
    unless sourcesOnly do
      files := files.push (FilePath.mk library / (key ++ ".lean"), bytes)
  for (dest, bytes) in files do
    if ← dest.pathExists then
      if (← IO.FS.readBinFile dest) == bytes then continue
    IO.FS.writeBinFile dest bytes

def main : List String → IO Unit
  | [root, entry] => stageClosure root entry.toName none
  | [root, entry, "--git"] => stageClosure root entry.toName (some "HEAD")
  | [root, entry, "--batch-sources", tree] => stageClosure root entry.toName (some tree) true
  | _ => throw (IO.userError "Usage: oma_stage.lean <root> <module> [--git | --batch-sources <tree>]")
