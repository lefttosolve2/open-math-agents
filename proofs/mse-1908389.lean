import OMAStatements.S_mse_1908389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1908389.main := by
  intro a c ha hc
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ a = x ^ 2 :=
    ⟨Real.sqrt a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ c = y ^ 2 :=
    ⟨Real.sqrt c, Real.sqrt_pos.2 hc, (Real.sq_sqrt hc.le).symm⟩
  have hs : Real.sqrt (x ^ 2 * y ^ 2) = x * y := by
    rw [← mul_pow]
    exact Real.sqrt_sq (by positivity)
  rw [hs]
  have key : (y ^ 2) ^ 2 / x ^ 2 + (x ^ 2) ^ 2 / y ^ 2 + 16 * (x * y) - 9 * (x ^ 2 + y ^ 2)
      = (x - y) ^ 4 * (x ^ 2 + 4 * x * y + y ^ 2) / (x ^ 2 * y ^ 2) := by
    field_simp
    ring
  have hq : 0 ≤ (x - y) ^ 4 * (x ^ 2 + 4 * x * y + y ^ 2) / (x ^ 2 * y ^ 2) :=
    div_nonneg (mul_nonneg (by positivity) (by nlinarith [mul_pos hx hy])) (by positivity)
  linarith
