import OMAStatements.S_mo_348073

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  rintro B _ ⟨f, hf, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
  let x : Fin 2 → ℝ := ![1, 0]
  obtain ⟨a, ha⟩ := h A (by norm_num [A, det_fin_two_of])
  obtain ⟨d, hd⟩ := h D (by norm_num [D, det_fin_two_of])
  have hx : x ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [x] at this
  have hA : A *ᵥ x ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_two] at this
  have hD : D *ᵥ x ≠ 0 := by
    intro he
    have := congrFun he 0
    norm_num [D, x, mulVec, dotProduct, Fin.sum_univ_two] at this
  have he : A *ᵥ (D *ᵥ x) = D *ᵥ (A *ᵥ x) := hf (by
    rw [ha _ hD, hd _ hA, ha _ hx, hd _ hx]
    ac_rfl)
  have := congrFun he 0
  norm_num [A, D, x, mulVec, dotProduct, Fin.sum_univ_two] at this
