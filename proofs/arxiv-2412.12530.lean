import OMAStatements.S_arxiv_2412_12530

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12530.main := by
  intro lam _
  have h_deriv : ∀ x, deriv (OMA.S_arxiv_2412_12530.kink lam) x =
      lam ^ 2 / Real.cosh (lam * x) ^ 2 := by
    intro x
    have h1 := (Real.hasDerivAt_sinh (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
    have h2 := (Real.hasDerivAt_cosh (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
    have hne : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hc : Real.cosh (lam * x) ^ 2 = 1 + Real.sinh (lam * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (lam * x)]
    have h_kink := (h1.div h2 hne).const_mul lam
    have h_eq : OMA.S_arxiv_2412_12530.kink lam =
        fun y => lam * (((Real.sinh ∘ HMul.hMul lam) / (Real.cosh ∘ HMul.hMul lam) : ℝ → ℝ) y) := by
      ext y
      exact congrArg (lam * ·) (Real.tanh_eq_sinh_div_cosh (lam * y))
    rw [h_eq, h_kink.deriv]
    simp only [Function.comp_apply, mul_one]
    field_simp
    rw [hc]
    ring
  constructor
  · ext x
    simp only [OMA.S_arxiv_2412_12530.miuraMinus, Pi.zero_apply, h_deriv x,
      OMA.S_arxiv_2412_12530.kink, Real.tanh_eq_sinh_div_cosh]
    have hne : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hc : Real.cosh (lam * x) ^ 2 = 1 + Real.sinh (lam * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (lam * x)]
    field_simp
    rw [hc]
    ring
  · ext x
    simp only [OMA.S_arxiv_2412_12530.miuraPlus, OMA.S_arxiv_2412_12530.soliton, h_deriv x,
      OMA.S_arxiv_2412_12530.kink, Real.tanh_eq_sinh_div_cosh]
    have hne : Real.cosh (lam * x) ≠ 0 := (Real.cosh_pos _).ne'
    have hc : Real.cosh (lam * x) ^ 2 = 1 + Real.sinh (lam * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (lam * x)]
    field_simp
    rw [hc]
    ring
