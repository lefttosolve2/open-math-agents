import OMAStatements.S_mo_262560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    exact zero_ne_one hA
  have hx : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
  have he : Complex.exp ((Complex.arg (B / A) : ℂ) * Complex.I) = B / A := by
    have := Complex.norm_mul_exp_arg_mul_I (B / A)
    rw [hx] at this
    simpa using this
  refine ⟨fun t => A * Complex.exp (((t * Complex.arg (B / A) : ℝ) : ℂ) * Complex.I),
    by fun_prop, by simp, ?_, ?_⟩
  · simp only [one_mul]
    rw [he]
    field_simp
  · intro t
    beta_reduce
    rw [norm_mul, hA, Complex.norm_exp_ofReal_mul_I, one_mul]
