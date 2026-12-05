import OMAStatements.S_mo_320767

open OMA.S_mo_320767

theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  let W := ContinuousLinearMap.id ℝ Input
  let P : Weight := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let Q : Weight := (0 : Input →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have p (x : Input) : P x = (x.1, 0) := rfl
  have q (x : Input) : Q x = (0, x.2) := rfl
  have hP : ‖P‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      rw [p]
      simpa [Prod.norm_def] using (le_max_left ‖x.1‖ ‖x.2‖)
    · have h := P.le_opNorm ((1, 0) : Input)
      simpa [p, Prod.norm_def] using h
  have hQ : ‖Q‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      rw [q]
      simpa [Prod.norm_def] using (le_max_right ‖x.1‖ ‖x.2‖)
    · have h := Q.le_opNorm ((0, 1) : Input)
      simpa [q, Prod.norm_def] using h
  let x : Input := (1, 0)
  refine ⟨W, (1 / 10 : ℝ) • P, (1 / 10 : ℝ) • Q, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [W]
  · norm_num [x, Prod.norm_def]
  · norm_num [norm_smul, W, hP]
  · norm_num [norm_smul, W, hQ]
  · norm_num [symmetricError, relu, W, x, p, Prod.norm_def]
  · norm_num [symmetricError, relu, W, x, q, Prod.norm_def]
