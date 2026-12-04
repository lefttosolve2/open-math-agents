import OMAStatements.S_arxiv_2611_25844

-- Problem: Polynomial spaces are locally Paley-Wiener: local spectral geometry, sampling, and interpolation
-- Upstream: formal-conjectures statements/arxiv-2611.25844.lean:0 (declaration OMA.S_arxiv_2611_25844.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  set R := OMA.S_arxiv_2611_25844.radius x with hR
  have hs : 0 < Real.sqrt (1 - x ^ 2) := by
    apply Real.sqrt_pos.mpr
    have := hx.1; have := hx.2; nlinarith
  have hRpos : 0 < R := by rw [hR, OMA.S_arxiv_2611_25844.radius]; positivity
  have hzR : z / Real.sqrt (1 - x ^ 2) = z * R := by
    rw [hR, OMA.S_arxiv_2611_25844.radius]; field_simp
  rw [hzR]
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
  have hfun : ∀ ξ : ℝ, Complex.exp (((z * ξ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((z * Complex.I) * ξ) := by
    intro ξ; congr 1; push_cast; ring
  rw [intervalIntegral.integral_congr (g := fun ξ : ℝ => Complex.exp ((z * Complex.I) * ξ))
    (fun ξ _ => hfun ξ)]
  by_cases hz : z = 0
  · subst hz
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Real.sinc_zero, Complex.ofReal_one]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hc : (z : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero
    have hzR0 : z * R ≠ 0 := mul_ne_zero hz hRpos.ne'
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero hzR0]
    push_cast
    rw [Complex.sin]
    have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    have e1 : (z : ℂ) * Complex.I * (R : ℂ) = (z * R) * Complex.I := by ring
    have e2 : (z : ℂ) * Complex.I * (-(R : ℂ)) = -((z : ℂ) * R) * Complex.I := by ring
    rw [e1, e2]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
