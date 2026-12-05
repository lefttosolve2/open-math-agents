import OMAStatements.S_mo_404475

namespace OMA.P_mo_404475

open OMA.S_mo_404475

theorem solution : ∀ d : ℕ,
    (∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℂ) ^ d *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 / (2 * 2)))) = Complex.I + (2 : ℂ) ^ d := by
  intro d
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have h1 : (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2))) = (Real.pi / 2) * Complex.I := by
    push_cast; ring
  have h2 : (2 * Real.pi * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2))) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I]
  push_cast
  simp

end OMA.P_mo_404475

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := OMA.P_mo_404475.solution
