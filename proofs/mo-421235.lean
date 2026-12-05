import OMAStatements.S_mo_421235
import Mathlib

open scoped BigOperators

/-!
# Proof for MO 421235

Verifies the sample mean, sample second moment, and constant-sample deviation
bound for `OMA.S_mo_421235.sample`.
-/

/-- Proof of `OMA.S_mo_421235.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, OMA.S_mo_421235.sample]
  · simp [Fin.sum_univ_four, OMA.S_mo_421235.sample]
    norm_num
  · intro n w
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel_left₀ _ hpos]
    fin_cases w <;> (simp [OMA.S_mo_421235.sample]; all_goals norm_num)
