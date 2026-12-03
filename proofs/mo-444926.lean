import OMAStatements.S_mo_444926

namespace OMA.P_mo_444926

theorem solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hden : ((n : ℝ) ^ 2 - (q : ℝ) ^ 2) ≠ 0 := by
      intro h0
      have hsq : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := sub_eq_zero.mp h0
      have hsq_nat : n ^ 2 = q ^ 2 := by exact_mod_cast hsq
      have : n = q := by nlinarith
      exact hne this
    have hrat : alpha = (((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2) : ℚ) := by
      push_cast
      rw [eq_div_iff hden]
      linarith
    exact ha ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), hrat.symm⟩
  subst hnq
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have hmp_nat : m ^ 2 = p ^ 2 := by exact_mod_cast hmp
  exact ⟨by nlinarith, rfl⟩

end OMA.P_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main :=
  OMA.P_mo_444926.solution
