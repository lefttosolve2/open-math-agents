import OMAStatements.S_mo_404475
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) ^ 2 / (2 * 2))) = Complex.I := by
    have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) ^ 2 / (2 * 2)) = (Real.pi : ℂ) / 2 * Complex.I := by
      ring
    rw [this, Complex.exp_pi_div_two_mul_I]
  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (2 * 2))) = 1 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (2 * 2)) = 2 * (Real.pi : ℂ) * Complex.I := by
      ring
    rw [this, Complex.exp_two_pi_mul_I]
  rw [Nat.cast_one, Nat.cast_ofNat, one_pow, one_mul, h1, h2, mul_one]
