import OMAStatements.S_mo_404475

-- Problem: mo-404475
-- Upstream: formal-conjectures statements/mo-404475.lean (declaration OMA.S_mo_404475.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the two terms are 1 * exp(i pi/2) = i and 2^d * exp(2 pi i) = 2^d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  have e1 : Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2))) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2)) =
        ((Real.pi : ℂ) / 2) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have e2 : Complex.exp (2 * Real.pi * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2))) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2)) =
        2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  rw [e1, e2]
  push_cast
  ring
