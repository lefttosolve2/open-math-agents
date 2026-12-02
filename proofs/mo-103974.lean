import OMAStatements.S_mo_103974

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk habc x hx
  by_contra hre
  push Not at hre
  have h1 : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr (by simp; linarith)
  have h2 : ‖Complex.exp (-((k : ℂ) * x))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr (by simp; nlinarith)
  have heq : x + a = -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))) := by
    linear_combination hx
  have hxa : x.re + a.re = -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re := by
    have := congrArg Complex.re heq
    simpa [Complex.add_re, Complex.neg_re] using this
  have hbd : -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re ≤ ‖b‖ + ‖c‖ := by
    calc
      -(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re
          ≤ |(b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))).re| := neg_le_abs _
      _ ≤ ‖b * Complex.exp (-x) + c * Complex.exp (-((k : ℂ) * x))‖ := Complex.abs_re_le_norm _
      _ ≤ ‖b * Complex.exp (-x)‖ + ‖c * Complex.exp (-((k : ℂ) * x))‖ := norm_add_le _ _
      _ = ‖b‖ * ‖Complex.exp (-x)‖ + ‖c‖ * ‖Complex.exp (-((k : ℂ) * x))‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ ‖b‖ * 1 + ‖c‖ * 1 := by gcongr
      _ = ‖b‖ + ‖c‖ := by ring
  linarith
