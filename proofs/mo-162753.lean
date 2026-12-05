import OMAStatements.S_mo_162753

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro H
  have hint : (∫ y in (0:ℝ)..1, Real.cos (2 * Real.pi * y)) = 0 := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.cos
      (c := 2 * Real.pi) (by positivity)
    rw [this]; simp
  have := (H (fun i j p => if i = 0 ∧ j = 0 then Real.cos (2 * Real.pi * p.2) else 0)
    ⟨fun i j => by
      show ContDiff ℝ _ (fun p : ℝ × ℝ => if i = 0 ∧ j = 0 then _ else _)
      split_ifs
      · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
      · exact contDiff_const,
     fun i j x y => by
      refine ⟨rfl, ?_⟩
      show (if i = 0 ∧ j = 0 then _ else _) = (if i = 0 ∧ j = 0 then _ else _)
      split_ifs
      · rw [mul_add, mul_one, Real.cos_add_two_pi]
      · rfl,
     fun i j p => by fin_cases i <;> fin_cases j <;> rfl,
     fun j x y => by fin_cases j <;> simp,
     by simp [hint]⟩).2.2.1 0 1 (0, 0)
  simp [OMA.S_mo_162753.starFirst] at this
