import OMAReductions.R_oeis_a236573_R1
import Mathlib

/-!
Step `oeis-a236573.R1.H1`.

The two leading hypotheses are mutually inconsistent (`n ≤ 100` and `712 < n`), so the step is vacuous.
-/

theorem OMA.solution : OMA.R_oeis_a236573_R1.H1 := by
  intro n h1 h2
  first
    | exact absurd h1 (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide : (100 : ℕ) < 713) (Nat.le_of_lt h2)))
    | have hf : False := by omega
      exact False.elim hf
    | (exfalso; omega)
