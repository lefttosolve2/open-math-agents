import OMAStatements.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    simp [OMA.S_mo_333425.flow, AddCircle.coe_period]
  · intro p t ht hfix
    have h1 : ((t : ℝ) : OMA.S_mo_333425.AngleCircle) = 0 := by
      have := congrArg Prod.fst hfix
      simpa [OMA.S_mo_333425.flow] using this
    have h2 : ((Real.sqrt 2 * t : ℝ) : OMA.S_mo_333425.AngleCircle) = 0 := by
      have := congrArg Prod.snd hfix
      simpa [OMA.S_mo_333425.flow] using this
    rw [AddCircle.coe_eq_zero_iff] at h1 h2
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    simp only [zsmul_eq_mul, mul_one] at hm hn
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hrat : (((n : ℚ) / (m : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [div_eq_iff hm0, hm, hn]
    exact irrational_sqrt_two ⟨(n : ℚ) / (m : ℚ), hrat⟩
