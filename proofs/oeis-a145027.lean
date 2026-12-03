-- Adapted from lefttosolve2/open-math-agents#41550 (Apache-2.0); modified.
import OMAStatements.S_oeis_a145027
import Mathlib

-- Note: the frozen statement only asserts the defining recurrence of `a` for n ≥ 4.
-- It does not mention A000382, so this proof does not establish the OEIS conjecture
-- described in the statement file's docstring (a(n) = A000382(n+2) - A000382(n+1)).
-- The earlier proof targeted a version with that second sequence, which is why
-- its `intro` failed against this statement.

theorem OMA.solution : type_of% @OMA.S_oeis_a145027.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  show OMA.S_oeis_a145027.a (m + 4) =
    OMA.S_oeis_a145027.a (m + 3) + OMA.S_oeis_a145027.a (m + 2) +
      OMA.S_oeis_a145027.a (m + 1)
  rfl
