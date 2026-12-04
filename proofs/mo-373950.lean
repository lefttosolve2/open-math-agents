import OMAStatements.S_mo_373950

open OMA.S_mo_373950

theorem OMA.solution : type_of% @OMA.S_mo_373950.main := by
  let x : Fin 2 → ℝ := ![0, 1]
  let y : Fin 2 → ℝ := ![0, 2]
  let w : Fin 2 → ℝ := fun _ => 1 / 2
  have hw : ∀ i, 0 < w i := by
    intro i
    norm_num [w]
  have hsum : (∑ i, w i) = 1 := by
    norm_num [w, Fin.sum_univ_two]
  refine ⟨x, y, w, w, ?_, ?_, hw, hw, hsum, hsum, rfl, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x] at h
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [y] at h
  · rintro ⟨e, _, h⟩
    have hd := h 0 1
    generalize e 0 = a at hd
    generalize e 1 = b at hd
    fin_cases a <;> fin_cases b <;> norm_num [x, y] at hd
