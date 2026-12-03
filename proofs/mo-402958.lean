import OMAStatements.S_mo_402958

namespace OMA.P_mo_402958

open OMA.S_mo_402958

theorem solution : ∀ (d : ℕ) (a : ℝ) (w : Fin d → ℝ), 0 < a →
    0 < 1/(a+∑ j, (w j)^2) ∧ 1/(a+∑ j, (w j)^2) ≤ 1/a := by
  intro d a w ha
  have hsum : 0 ≤ ∑ j : Fin d, (w j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hden : 0 < a + ∑ j, (w j) ^ 2 := by linarith
  exact ⟨one_div_pos.mpr hden, one_div_le_one_div_of_le ha (by linarith)⟩

end OMA.P_mo_402958

theorem OMA.solution : type_of% @OMA.S_mo_402958.main := OMA.P_mo_402958.solution
