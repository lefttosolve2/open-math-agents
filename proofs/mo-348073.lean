import OMAStatements.S_mo_348073

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _
  rintro ⟨f, hf, hA⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![1, 0]
  have detA : A.det ≠ 0 := by norm_num [A, det_diagonal, Fin.prod_univ_two]
  obtain ⟨c, hc⟩ := hA A detA
  have hx : x ≠ 0 := by
    intro he
    have h := congrFun he 1
    norm_num [x] at h
  have hy : y ≠ 0 := by
    intro he
    have h := congrFun he 0
    norm_num [y] at h
  have fix : A *ᵥ x = x := by
    ext i
    fin_cases i <;> norm_num [A, x, mulVec_diagonal]
  have nc : c = 0 := by
    have h := hc x hx
    rw [fix] at h
    exact add_left_cancel (show f x + c = f x + 0 by simpa using h.symm)
  have he : A *ᵥ y = y := hf (by simpa [nc] using hc y hy)
  have h := congrFun he 0
  norm_num [A, y, mulVec_diagonal] at h
