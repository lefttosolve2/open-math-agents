import OMAStatements.S_mo_91183

namespace OMA.P_mo_91183

open OMA.S_mo_91183

theorem solution : ∃ (x : Fin 3 → ℝ × ℝ) (u z : Fin 3 → ℝ) (s v : ℝ),
    Function.Injective x ∧ 0 < s ∧ (∑ i, (u i)^2) = 1 ∧ v^2 = 1 ∧
    (∀ i, column x i = u i * s * v) ∧ loss (column x) z = 0 ∧
    loss (column x) z < loss (column x) (fun i => u i * Real.sqrt s) := by
  refine ⟨![(3, 0), (0, 1), (4, 0)], ![3 / 5, 0, 4 / 5], ![3, 0, 4], 15, 1,
    ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simp [Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> (simp [column]; try norm_num)
  · simp [loss, column, Fin.sum_univ_three]
  · simp [loss, column, Fin.sum_univ_three]
    have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
    have hpos : (0 : ℝ) < (9 - 3 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)) ^ 2 := by
      have : 3 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15) = 27 / 5 := by
        calc 3 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)
            = 9 / 25 * (Real.sqrt 15 * Real.sqrt 15) := by ring
          _ = 9 / 25 * 15 := by rw [hsq]
          _ = 27 / 5 := by norm_num
      rw [this]
      norm_num
    nlinarith [sq_nonneg (0 * 3 + 1 * 0 - 0 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)),
      sq_nonneg (4 * 3 + 0 * 0 - 4 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15))]

end OMA.P_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := OMA.P_mo_91183.solution
