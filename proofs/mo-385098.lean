import OMAStatements.S_mo_385098

theorem OMA.solution : type_of% @OMA.S_mo_385098.main := by
  constructor
  · intro z hz
    apply sq_pos_of_pos
    rw [norm_pos_iff]
    intro h
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h
    rw [hz1, norm_neg, norm_one] at hz
    linarith
  · intro ε hε
    set δ : ℝ := min (1 / 2) (Real.sqrt ε / 2)
    have hδpos : 0 < δ := lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr hε))
    have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
    have hδsq : δ ≤ Real.sqrt ε / 2 := min_le_right _ _
    refine ⟨((-(1 - δ) : ℝ) : ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    · have hadd : (1 : ℂ) + ((-(1 - δ) : ℝ) : ℂ) = (δ : ℂ) := by
        push_cast
        ring
      rw [hadd, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      have hsq : δ ^ 2 ≤ (Real.sqrt ε / 2) ^ 2 := by nlinarith
      have hr : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hε)]
        norm_num
      linarith
