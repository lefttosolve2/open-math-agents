import OMAStatements.S_mse_3247025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3247025.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (3 / Real.sqrt 2) ^ 2 = 9 / 2 := by rw [div_pow, h2]; norm_num
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 2 + 2), ← sq_eq_sq_iff_eq_or_eq_neg, hc]
  constructor
  · intro h
    rcases abs_cases (x ^ 2 - 11) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h <;> linarith
  · intro h
    rw [abs_of_neg (by linarith)]
    linarith
