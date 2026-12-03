import OMAStatements.S_mo_172463

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  refine ⟨fun a => ?_, ?_⟩
  · intro p K i j
    have h1 : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [K, p, Fin.sum_univ_two] <;> field_simp <;> ring
  · have hc : Continuous (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) := by
      apply Continuous.pow
      apply Continuous.div continuous_id (by fun_prop)
      intro x
      positivity
    have := hc.tendsto 0
    simpa using this
