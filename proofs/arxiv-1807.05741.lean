import OMAStatements.S_arxiv_1807_05741

open OMA.S_arxiv_1807_05741

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_05741.main := by
  refine ⟨fun n β => ?_, fun n κ₃ κ₄ => ?_⟩
  · simp only [expect₁, mass₁, vals₁, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · simp only [expect₂, mass₂, vals₂, cumulant₃, cumulant₄, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro h
    have h1 : 0 ≤ 1 / 6 + (Real.sqrt n * κ₃ - n * κ₄) / 6 := h 1
    have h3 : 0 ≤ 1 / 6 - (Real.sqrt n * κ₃ + n * κ₄) / 6 := h 3
    norm_num [abs_of_nonneg, abs_of_nonpos]
    nlinarith
