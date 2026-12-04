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

private def indexLibrary (root : FilePath) (directory modulePrefix : String) (fromGit : Bool) (revision : String) :
    IO ModuleIndex := do
  let paths ← if fromGit then do
    let listing ← readGit root #["ls-tree", "-z", "--name-only", revision, "--", directory ++ "/"]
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

private def stageClosure (root : FilePath) (entry : Name) (fromGit : Bool) (commit : Option String := none) : IO Unit := do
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
      | none => indexLibrary root directory modulePrefix fromGit (commit.getD "HEAD")
    indexes := indexes.insert library index
    let some (some source) := index[key]?
      | throw (IO.userError s!"No unique merged source for {name}")
    let bytes ← match commit with
      | some revision => pure (← readGit root #["cat-file", "blob", revision ++ ":" ++ source.toString]).toUTF8
      | none => do
        let sourcePath := if fromGit then root / source else source
        -- Reuse an exact source already materialized for lint when available.
        if fromGit && !(← sourcePath.pathExists) then
          let _ ← readGit root #["--literal-pathspecs", "restore", "--ignore-skip-worktree-bits",
                                "--source=HEAD", "--worktree", "--", source.toString]
        IO.FS.readBinFile sourcePath
    let some content := String.fromUTF8? bytes
      | throw (IO.userError s!"Invalid UTF-8 in {source}")
    let (imports, _, messages) ← Elab.parseImports content (some source.toString)
    if messages.hasErrors then
      throw (IO.userError s!"Could not parse imports in {source}")
    for imported in imports do
      if (mergedLibrary imported.module).isSome then
        pending := pending.push imported.module
    let dest := FilePath.mk library / (key ++ ".lean")
    files := files.push (dest, bytes)
  for (dest, bytes) in files do
    if ← dest.pathExists then
      if (← IO.FS.readBinFile dest) == bytes then continue
    IO.FS.writeBinFile dest bytes

def main : List String → IO Unit
  | [root, entry] => stageClosure root entry.toName false
  | [root, entry, "--git"] => stageClosure root entry.toName true
  | [root, entry, "--rev", rev] => stageClosure root entry.toName true (some rev)
  | _ => throw (IO.userError "Usage: oma_stage.lean <root> <module> [--git | --rev <commit>]")
