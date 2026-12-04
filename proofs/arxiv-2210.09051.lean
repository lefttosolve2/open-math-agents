import OMAStatements.S_arxiv_2210_09051

open Matrix OMA.S_arxiv_2210_09051

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨h00, h11, hdet⟩
    simp only [cell, Set.mem_setOf_eq, twist, corner, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two] at hdet ⊢
    refine ⟨by simp [h00], by rw [h11]; norm_num, ?_⟩
    rw [h00] at hdet ⊢
    ring_nf at hdet ⊢
    exact hdet
  · rintro A ⟨h00, h11, hdet⟩
    simp only [cell, Set.mem_setOf_eq, untwist, corner, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two] at hdet ⊢
    refine ⟨by simp [h00], by rw [h11]; norm_num, ?_⟩
    rw [h00] at hdet ⊢
    ring_nf at hdet ⊢
    exact hdet
  · intro A _
    unfold untwist twist
    abel
  · intro A _
    unfold twist untwist
    abel
  · intro b x hmem
    rcases hmem with ⟨h00, _, _⟩
    simp only [upper, lower, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    have hbx : 1 + b * x = 0 := by linear_combination h00
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist, corner, upper, lower, Matrix.mul_apply, Fin.sum_univ_two]
    · exact Or.inl hbx
    · linear_combination hbx
