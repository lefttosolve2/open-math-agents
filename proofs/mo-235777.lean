import OMAStatements.S_mo_235777
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  constructor
  · rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  · simp [Polynomial.bernoulli_one]
