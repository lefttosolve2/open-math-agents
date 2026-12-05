import OMAStatements.S_mo_275306

namespace OMA.P_mo_275306

theorem solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have h1 : (∫ x in (0 : ℝ)..N, x ^ (-alpha)) = N ^ (1 - alpha) / (1 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (-alpha + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
    congr 1 <;> ring
  have h2 : (∫ x in (0 : ℝ)..N, x ^ (1 - alpha)) = N ^ (2 - alpha) / (2 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have h0 : (0 : ℝ) ^ (1 - alpha + 1) = 0 := Real.zero_rpow (by linarith)
    rw [h0, sub_zero]
    congr 1 <;> ring
  rw [h1, h2]
  have hNpow : N * N ^ (1 - alpha) = N ^ (2 - alpha) := by
    conv_lhs => arg 1; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    congr 1
    ring
  have hne1 : 1 - alpha ≠ 0 := by linarith
  have hne2 : 2 - alpha ≠ 0 := by linarith
  rw [mul_div_assoc', hNpow]
  field_simp [hne1, hne2]
  ring

end OMA.P_mo_275306

theorem OMA.solution : type_of% @OMA.S_mo_275306.main :=
  OMA.P_mo_275306.solution
