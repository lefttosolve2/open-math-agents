import OMAStatements.S_mo_275306
open OMA.S_mo_275306
namespace OMAAux_S_mo_275306

theorem main_aux : ∀ (alpha N : ℝ) (ha0 : 0 < alpha) (ha1 : alpha < 1) (hN : 0 < N),
    N * (∫ x in (0 : ℝ)..N, x ^ (-alpha)) -
        (∫ x in (0 : ℝ)..N, x ^ (1-alpha)) =
      N ^ (2-alpha) / ((1-alpha)*(2-alpha))  := by
  intro α N h0 h1 hN
  have hA : (0 : ℝ) < 1 - α := by linarith
  have hB : (0 : ℝ) < 2 - α := by linarith
  rw [integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  have e1 : -α + 1 = 1 - α := by ring
  have e2 : 1 - α + 1 = 2 - α := by ring
  rw [e1, e2, sub_zero, sub_zero]
  have e3 : N ^ (2 - α) = N * N ^ (1 - α) := by
    have : (2 : ℝ) - α = 1 + (1 - α) := by ring
    rw [this, Real.rpow_add hN, Real.rpow_one]
  rw [e3]
  have a0 : (1 : ℝ) - α ≠ 0 := hA.ne'
  have b0 : (2 : ℝ) - α ≠ 0 := hB.ne'
  field_simp
  ring
end OMAAux_S_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by exact @OMAAux_S_mo_275306.main_aux
