import OMAStatements.S_mo_267261

private lemma core (p : ℝ) (hp : 1 < p) :
    1 / (1 - p⁻¹ ^ 2) = p / (p - p⁻¹) := by
  have hpi : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hden1 : 1 - p⁻¹ ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - p⁻¹ ^ 2 := by
      have h2 : p⁻¹ ^ 2 < 1 := by
        have hmul : p⁻¹ * p⁻¹ < 1 * 1 := by
          apply mul_lt_mul hpi (le_of_lt hpi) (by positivity) (by linarith)
        calc p⁻¹ ^ 2 = p⁻¹ * p⁻¹ := by ring
          _ < 1 * 1 := hmul
          _ = 1 := by ring
      linarith
    exact ne_of_gt hpos
  have hden2 : p - p⁻¹ ≠ 0 := by
    have h1 : p⁻¹ < 1 := hpi
    have h2 : (1 : ℝ) < p := hp
    have hpos : 0 < p - p⁻¹ := by linarith
    exact ne_of_gt hpos
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · have hnorm : ‖Real.exp (-t)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have h := hasSum_geometric_of_norm_lt_one hnorm
    rw [inv_eq_one_div] at h
    have hfun : (fun n : ℕ => Real.exp (-((n : ℝ) * t))) = (fun n : ℕ => Real.exp (-t) ^ n) := by
      ext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hfun]
    exact h
  · have hp : 1 < Real.exp (t / 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hq : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := by
      rw [Real.exp_neg]
    have hpq : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpq, hq]
    exact core _ hp
  · have hp : 1 < Real.exp (t / 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hq : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := by
      rw [Real.exp_neg]
    have hpq : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [Real.sinh_eq, hpq, hq]
    rw [show (2 : ℝ) * ((Real.exp (t / 2) - (Real.exp (t / 2))⁻¹) / 2) =
        Real.exp (t / 2) - (Real.exp (t / 2))⁻¹ by ring]
    exact core _ hp
