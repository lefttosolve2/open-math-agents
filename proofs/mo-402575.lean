import OMAStatements.S_mo_402575

open Matrix
open OMA.S_mo_402575

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  dsimp only
  have hden : 1 - r ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - r ^ 2 := by
      have h1 : 0 < 1 - r := by linarith
      have h2 : 0 < 1 + r := by linarith
      have hmul : 0 < (1 - r) * (1 + r) := mul_pos h1 h2
      have hEq : (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
      rw [hEq] at hmul
      exact hmul
    exact ne_of_gt hpos
  have h1pr : 1 + r ≠ 0 := by
    have h : 0 < 1 + r := by linarith
    exact ne_of_gt h
  have hKJ : (!![1, r; r, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2);
          -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hden] <;> ring
  have hsum :
      (∑ i, ∑ j,
        (!![1 / (1 - r ^ 2), -r / (1 - r ^ 2);
            -r / (1 - r ^ 2), 1 / (1 - r ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) i j) =
        2 / (1 + r) := by
    simp [Fin.sum_univ_two]
    field_simp [hden, h1pr] <;> ring
  constructor
  · exact hKJ
  constructor
  · exact hsum
  · rw [hsum]
    have hpos : 0 < 1 + r := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith [hr0]
