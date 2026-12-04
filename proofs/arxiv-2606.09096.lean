import OMAStatements.S_arxiv_2606_09096

-- Problem: Weil's quadratic form via the screw function
-- Upstream: formal-conjectures statements/arxiv-2606.09096.lean:0 (declaration OMA.S_arxiv_2606_09096.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  open OMA.S_arxiv_2606_09096 in
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set w : ℂ := z + (Real.pi : ℂ) * n / a with hw
  have hfun : ∀ x : ℝ, intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp (Complex.I * w * x) := by
    intro x
    rw [OMA.S_arxiv_2606_09096.intervalMode, ← Complex.exp_add]
    congr 1
    rw [hw]; ring
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => Complex.exp (Complex.I * w * x))
    (fun x _ => hfun x)]
  split_ifs with h0
  · simp only [h0, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      mul_one]
    rw [Complex.real_smul]
    push_cast; ring
  · have hc : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero h0
    rw [integral_exp_mul_complex hc]
    have key : (a : ℂ) * z + n * (Real.pi : ℂ) = a * w := by
      rw [hw]; field_simp
    rw [key, Complex.sin]
    have e1 : Complex.I * w * ((a : ℝ) : ℂ) = a * w * Complex.I := by ring
    have e2 : Complex.I * w * ((-a : ℝ) : ℂ) = -(a * w) * Complex.I := by push_cast; ring
    rw [e1, e2]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
