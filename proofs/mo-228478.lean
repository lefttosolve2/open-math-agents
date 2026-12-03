import OMAStatements.S_mo_228478

open OMA.S_mo_228478 in
theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  have hr : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
  have h1 : nrm ((1 : ℝ), (0 : ℝ)) = 1 := by simp [nrm, dot]
  have h2 : nrm ((1 / 2 : ℝ), (1 : ℝ)) = Real.sqrt (5 / 4) := by
    unfold nrm dot; congr 1; norm_num
  have hmax : max (nrm ((1 : ℝ), (0 : ℝ))) (nrm ((1 / 2 : ℝ), (1 : ℝ))) = Real.sqrt (5 / 4) := by
    rw [h1, h2]
    apply max_eq_right
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have key : 1 / 2 * Real.sqrt 2 * Real.sqrt (5 / 4) < Real.sqrt (13 / 16) := by
    rw [Real.lt_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(1, 0), (1 / 2, 1), (3 / 4, 1 / 2), 1 / 2, 1 / 2, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · simp only [dot]; norm_num
    · simp only [dot, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul]; norm_num
  · ext <;> simp <;> norm_num
  · rw [hmax, hf]
    convert key using 1
    unfold nrm dot
    congr 1
    simp
    norm_num
  · rw [hmax, hr]
    convert key using 1
    unfold nrm dot
    congr 1
    simp
    norm_num
