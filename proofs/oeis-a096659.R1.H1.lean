import OMAReductions.R_oeis_a096659_R1
import Mathlib

/-!
Step `oeis-a096659.R1.H1`.

A096659 on `1 ≤ n ≤ 20`: an explicit constant `C` (at most 421) such that
`x ^ 2 + (2 * n - 1) * x + C` is prime for every `x ≤ n`. Each inner range is split by
`interval_cases` and every primality test is a literal computation below 1600.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_oeis_a096659_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · exact ⟨3, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨3, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨5, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨23, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨31, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨47, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨59, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨13, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨29, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨17, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨37, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨23, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨47, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨73, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨251, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨281, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨313, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨347, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨383, fun x hx => by interval_cases x <;> decide⟩
  · exact ⟨421, fun x hx => by interval_cases x <;> decide⟩
