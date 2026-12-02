import OMAStatements.S_mo_402575

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr₀ hr₁
  have hp : 0 < 1 + r := by linarith
  have hd : 1 - r ^ 2 ≠ 0 := by
    have h := mul_pos (sub_pos.mpr hr₁) hp
    nlinarith
  dsimp only
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hd] <;> ring
  · have hs : (∑ i : Fin 2, ∑ j : Fin 2,
        (!![1/(1-r^2),-r/(1-r^2); -r/(1-r^2),1/(1-r^2)] :
          Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 / (1 + r) := by
      simp only [Fin.sum_univ_two]
      change 1 / (1 - r ^ 2) + (-r / (1 - r ^ 2)) +
        (-r / (1 - r ^ 2) + 1 / (1 - r ^ 2)) = 2 / (1 + r)
      field_simp [hd, ne_of_gt hp] <;> ring
    refine ⟨hs, ?_⟩
    rw [hs]
    exact (div_le_iff₀ hp).2 (by linarith)