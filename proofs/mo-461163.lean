import OMAStatements.S_mo_461163

open OMA.S_mo_461163

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  constructor
  · refine ⟨-1, 2, 1, ⟨1 / 4, by norm_num, ?_⟩, ?_⟩
    · intro x y
      nlinarith [sq_nonneg (x - y), sq_nonneg y]
    · rintro ⟨p, hp, h⟩
      have hbad := h 1 (by norm_num)
      linarith
  · refine ⟨-1 / 2, ⟨1, by norm_num, ?_⟩, ?_⟩
    · intro D _ hD _
      norm_num [hD]
    · rintro ⟨p, hp, h⟩
      let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
      have hD : contraction D := by
        intro x y
        simpa [D] using sq_nonneg x
      have hbad := h D hD
      norm_num [D] at hbad
      linarith
