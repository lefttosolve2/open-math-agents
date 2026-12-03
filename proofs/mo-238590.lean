import OMAStatements.S_mo_238590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  have hpos : (0:ℝ) < C + 2 := by linarith
  obtain ⟨t, ht0, ht1, htC⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ C * t ^ 2 < t := by
    refine ⟨1 / (C + 2), by positivity, ?_, ?_⟩
    · rw [div_lt_one hpos]; linarith
    · rw [show C * (1 / (C+2))^2 = (1/(C+2)) * (C / (C+2)) by ring]
      have h1 : 0 < 1 / (C+2) := by positivity
      have h2 : C / (C+2) < 1 := by rw [div_lt_one hpos]; linarith
      nlinarith
  refine ⟨t, ht0, ht1, htC, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [OMA.S_mo_238590.A, Matrix.sub_apply, Matrix.smul_apply]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_238590.A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_238590.A] <;>
      rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg t]
