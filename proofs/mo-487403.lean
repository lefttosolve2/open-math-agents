import OMAStatements.S_mo_487403

namespace OMA.P_mo_487403

open OMA.S_mo_487403

theorem solution : type_of% @OMA.S_mo_487403.main := by
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have hlt12 : Real.arctan 1 < Real.arctan 2 := Real.arctan_strictMono (by norm_num)
  have hlt17 : Real.arctan 1 < Real.arctan 7 := Real.arctan_strictMono (by norm_num)
  have h2lt : Real.arctan 2 < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  have h7lt : Real.arctan 7 < Real.pi / 2 := Real.arctan_lt_pi_div_two 7
  have h3 : Real.arctan 3 = 3 * Real.arctan 1 - Real.arctan 2 := by
    have hmem : -(Real.pi / 2) < 3 * Real.arctan 1 - Real.arctan 2 ∧
        3 * Real.arctan 1 - Real.arctan 2 < Real.pi / 2 := by
      constructor <;> linarith [Real.pi_pos]
    have htan : Real.tan (3 * Real.arctan 1 - Real.arctan 2) = 3 := by
      rw [h1, Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
        Real.sin_arctan, Real.cos_arctan]
      have hs34 : Real.sin (3 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
        rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
          Real.sin_pi_sub, Real.sin_pi_div_four]
      have hc34 : Real.cos (3 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
        rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_four]
      rw [hs34, hc34]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hs5 : Real.sqrt (1 + (2 : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp [hs2, hs5]
      ring
    conv_lhs => rw [← htan]
    rw [Real.arctan_tan hmem.1 hmem.2]
  have h7 : Real.arctan 7 = 2 * Real.arctan 2 - Real.arctan 1 := by
    have hA_mem : -(Real.pi / 2) < 2 * Real.arctan 2 - Real.pi ∧
        2 * Real.arctan 2 - Real.pi < Real.pi / 2 := by
      constructor <;> linarith [Real.pi_pos]
    have hB_mem : -(Real.pi / 2) < Real.arctan 7 + Real.arctan 1 - Real.pi ∧
        Real.arctan 7 + Real.arctan 1 - Real.pi < Real.pi / 2 := by
      constructor <;> linarith [Real.pi_pos]
    have htanA : Real.tan (2 * Real.arctan 2 - Real.pi) = -(4 / 3 : ℝ) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi, Real.cos_sub_pi,
        Real.sin_two_mul, Real.cos_two_mul, Real.sin_arctan, Real.cos_arctan]
      have hsq : Real.sqrt (1 + (2 : ℝ) ^ 2) ^ 2 = 5 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      have hs5 : Real.sqrt (1 + (2 : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp [hs5]
      rw [hsq]
      norm_num
    have htanB : Real.tan (Real.arctan 7 + Real.arctan 1 - Real.pi) = -(4 / 3 : ℝ) := by
      rw [h1, Real.tan_eq_sin_div_cos, Real.sin_sub_pi, Real.cos_sub_pi,
        Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hs50 : Real.sqrt (1 + (7 : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp [hs2, hs50]
      ring
    have heq : 2 * Real.arctan 2 - Real.pi = Real.arctan 7 + Real.arctan 1 - Real.pi := by
      rw [← Real.arctan_tan hA_mem.1 hA_mem.2, ← Real.arctan_tan hB_mem.1 hB_mem.2, htanA, htanB]
    linarith
  rw [h3, h7]
  ring


end OMA.P_mo_487403

theorem OMA.solution : type_of% @OMA.S_mo_487403.main :=
  OMA.P_mo_487403.solution
