import OMAStatements.S_oeis_a211873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a211873.main := by
  intro b hb _
  have e : OMA.S_oeis_a211873.fromDigits b [2, 3, 5] = 2 * b ^ 2 + 3 * b + 5 := by
    simp [OMA.S_oeis_a211873.fromDigits, List.foldl]
    ring
  rw [e]
  exact hb
