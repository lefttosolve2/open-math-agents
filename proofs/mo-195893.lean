-- Adapted from lefttosolve2/open-math-agents#91399 (Apache-2.0); modified.
import OMAStatements.S_mo_195893

theorem OMA.solution : type_of% @OMA.S_mo_195893.main := by
  intro a b c d
  constructor <;> ring