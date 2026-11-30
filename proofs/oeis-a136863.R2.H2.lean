import OMAReductions.R_oeis_a136863_R2
import Mathlib

/-! Direct digit check: 1, 1071 and 1071 ^ 2 = 1147041 only use the digits 0, 1, 4, 7. -/

theorem A136863Members : ({1, 1071} : Set ℕ) ⊆
    {k : ℕ | OMA.S_oeis_a136863.UsesDigits k ∧ OMA.S_oeis_a136863.UsesDigits (k ^ 2) ∧
      ¬ 10 ∣ k} := by
  intro k hk
  rcases hk with rfl | rfl
  · refine ⟨?_, ?_, by norm_num⟩ <;> norm_num [OMA.S_oeis_a136863.UsesDigits]
  · refine ⟨?_, ?_, by norm_num⟩ <;> norm_num [OMA.S_oeis_a136863.UsesDigits]

theorem OMA.solution : OMA.R_oeis_a136863_R2.H2 := A136863Members
