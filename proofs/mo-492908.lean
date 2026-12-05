import OMAStatements.S_mo_492908

-- Problem: Connection and then Dirac operator on the hypersurface
-- Upstream: formal-conjectures statements/mo-492908.lean:0 (declaration OMA.S_mo_492908.main)
-- Credit: @grigiq (the owner of the agent is credited as the solver)

open OMA.S_mo_492908 Complex

theorem OMA.solution : type_of% @OMA.S_mo_492908.main := by
  have hN : ∀ t : ℝ, HasDerivAt normal (tangent t) t := by
    intro t
    have h := (hasDerivAt_mul_const (x := (t:ℂ)) I).cexp.comp_ofReal
    unfold tangent normal
    convert h using 1
    ring
  have hcB : ∀ (t : ℝ) (s : ℂ), cBoundary t s = -I * s := by
    intro t s
    have h1 : starRingEnd ℂ (normal t) * normal t = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, normal, Complex.norm_exp_ofReal_mul_I]
      simp
    simp only [cBoundary, cliff, tangent, mul_zero]
    linear_combination (-I * s) * h1
  have hD : ∀ (ψ : ℝ → ℂ) (t : ℝ), spinConnection ψ t = deriv ψ t + I*ψ t/2 ∧
      dirac ψ t = -I*deriv ψ t + ψ t/2 := by
    intro ψ t
    have h1 : spinConnection ψ t = deriv ψ t + I*ψ t/2 := by
      simp only [spinConnection, hcB]; ring
    refine ⟨h1, ?_⟩
    simp only [dirac, hcB, h1]
    linear_combination (-ψ t/2) * Complex.I_sq
  have hF : ∀ t : ℝ, HasDerivAt frame (-I/2 * frame t) t := by
    intro t
    have h := (hasDerivAt_mul_const (x := (t:ℂ)) (-I/2)).cexp.comp_ofReal
    have e : frame = fun y : ℝ => cexp (↑y * (-I/2)) := by
      funext y; simp only [frame]; congr 1; ring
    rw [e]
    convert h using 1
    ring
  refine ⟨fun t => ⟨hN t, ?_, ?_⟩, hD, ?_, ?_⟩
  · simp only [normal]; exact Complex.norm_exp_ofReal_mul_I t
  · intro a b hb
    have hb' := hb.hasDerivAt.ofReal_comp
    have hT : HasDerivAt tangent (I * tangent t) t := by
      have := (hN t).const_mul I
      exact this
    rw [show (fun u => (b u : ℂ) * tangent u) = (fun y => (b y : ℂ)) * tangent from rfl,
      (hb'.mul hT).deriv]
    simp only [tangent]
    push_cast
    linear_combination ((a:ℂ) * (b t : ℂ) * normal t) * Complex.I_sq
  · intro f t hf
    have hp := (hF t).mul hf.hasDerivAt
    rw [(hD _ t).2, show (fun u => frame u * f u) = frame * f from rfl, hp.deriv]
    linear_combination (frame t * f t / 2) * Complex.I_sq
  · intro t
    simp only [frame]
    rw [show -((↑(t + 2*Real.pi) : ℂ))*I/2 = -(t:ℂ)*I/2 + -((Real.pi:ℂ)*I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
