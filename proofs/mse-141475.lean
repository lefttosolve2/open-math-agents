import OMAStatements.S_mse_141475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_141475.main := by
  intro x y h
  by_cases hx : x = 0
  · refine ⟨1, ?_⟩
    rw [hx]
    ring
  by_cases hy : y = 0
  · refine ⟨1, ?_⟩
    rw [hy]
    ring
  have hxy : 2 * x ^ 2 * y ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hx)) (pow_ne_zero 2 hy)
  refine ⟨(x ^ 5 - y ^ 5) / (2 * x ^ 2 * y ^ 2), ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hxy)]
  have e : (x ^ 5 - y ^ 5) ^ 2 = (x ^ 5 + y ^ 5) ^ 2 - 4 * x ^ 5 * y ^ 5 := by ring
  rw [e, h]
  ring
