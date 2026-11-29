import OMAStatements.S_mo_402575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  have hpos : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
  have h1 : (1 : ℝ) - r ^ 2 ≠ 0 := hpos.ne'
  have h2 : (1 : ℝ) + r ≠ 0 := by linarith
  have h3 : (1 : ℝ) - r ≠ 0 := by linarith
  have hsum : (1 / (1 - r ^ 2) + -r / (1 - r ^ 2)) + (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2)) =
      2 / (1 + r) := by
    rw [show (1 : ℝ) - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp <;> ring
  have e11 : 1 * (1 / (1 - r ^ 2)) + r * (-r / (1 - r ^ 2)) = 1 := by field_simp <;> ring
  have e12 : 1 * (-r / (1 - r ^ 2)) + r * (1 / (1 - r ^ 2)) = 0 := by field_simp <;> ring
  have e21 : r * (1 / (1 - r ^ 2)) + 1 * (-r / (1 - r ^ 2)) = 0 := by field_simp <;> ring
  have e22 : r * (-r / (1 - r ^ 2)) + 1 * (1 / (1 - r ^ 2)) = 1 := by field_simp <;> ring
  show (!![1, r; r, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] = 1 ∧
    (∑ i, ∑ j, (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1 + r) ∧
    (∑ i, ∑ j, (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ) i j) ≤ 2
  have hS : (∑ i, ∑ j, (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2); -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1 + r) := by
    simp only [Fin.sum_univ_two]
    exact hsum
  refine ⟨?_, hS, ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two, e11, e12, e21, e22]
  · rw [hS, div_le_iff₀ (by linarith)]
    linarith
