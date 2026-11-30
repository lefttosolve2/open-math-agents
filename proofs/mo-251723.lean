import OMAStatements.S_mo_251723

-- Entrywise, M² = 1 and det M = -1 give a(a+d) = b(a+d) = c(a+d) = d(a+d) = 0, and M ≠ 0, so
-- trace M = a + d = 0; then charpoly = X² - (tr M) X + det M = X² - 1.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hdet
  have e00 := congrFun (congrFun hM 0) 0
  have e01 := congrFun (congrFun hM 0) 1
  have e10 := congrFun (congrFun hM 1) 0
  have e11 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  rw [Matrix.det_fin_two] at hdet
  have htr : M 0 0 + M 1 1 = 0 := by
    by_contra hne
    have ha : M 0 0 = 0 := by
      have : M 0 0 * (M 0 0 + M 1 1) = 0 := by linear_combination e00 + hdet
      exact (mul_eq_zero.1 this).resolve_right hne
    have hd : M 1 1 = 0 := by
      have : M 1 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e11 + hdet
      exact (mul_eq_zero.1 this).resolve_right hne
    have hb : M 0 1 = 0 := by
      have : M 0 1 * (M 0 0 + M 1 1) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right hne
    rw [ha, hd, hb] at hdet
    norm_num at hdet
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, htr, hdet]
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.one_apply]
    linear_combination hdet - htr
  · rw [Matrix.det_fin_two]
    simp [Matrix.add_apply, Matrix.one_apply]
    linear_combination hdet + htr
