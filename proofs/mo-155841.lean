import OMAStatements.S_mo_155841

open Complex

private lemma ccos_nat_mul_pi (n : ℕ) : Complex.cos ((n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
  have h : Complex.cos (((n : ℝ) * Real.pi : ℝ) : ℂ) = (Real.cos ((n : ℝ) * Real.pi) : ℂ) :=
    (Complex.ofReal_cos _).symm
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at h
  rw [h, Real.cos_nat_mul_pi]
  push_cast
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  -- Wilson's theorem: p ∣ (p - 1)! + 1
  have hwilson : p ∣ (p - 1).factorial + 1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hw0 : ((((p - 1).factorial + 1 : ℕ) : ZMod p)) = 0 := by
      push_cast
      rw [hw, neg_add_cancel]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hw0
  obtain ⟨k, hk⟩ := hwilson
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  let f : ℂ → ℂ := fun z => (Real.pi : ℂ) * (Complex.Gamma z + 1) / z
  let h : ℂ → ℂ := fun z => Complex.sin (f z)
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpU : (p : ℂ) ∈ U := by
    simp only [U, Set.mem_setOf_eq, Complex.natCast_re]
    exact Nat.cast_pos.mpr hp_pos
  have hGamma_diff : DifferentiableOn ℂ Complex.Gamma U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hz' : 0 < z.re := hz
    linarith
  have hf_diff : DifferentiableOn ℂ f U := by
    refine (DifferentiableOn.const_mul (hGamma_diff.add (differentiableOn_const 1)) _).div
      differentiableOn_id fun z hz => ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    have hz' : 0 < z.re := hz
    linarith
  have hg_diff : DifferentiableOn ℂ g U :=
    Complex.differentiable_sin.comp_differentiableOn (differentiableOn_id.const_mul _)
  have hh_diff : DifferentiableOn ℂ h U :=
    Complex.differentiable_sin.comp_differentiableOn hf_diff
  have hf_ana : AnalyticAt ℂ f (p : ℂ) := hf_diff.analyticAt (hU_open.mem_nhds hpU)
  -- Values at p: g p = 0 and h p = 0
  have hgp : g (p : ℂ) = 0 := by
    dsimp [g]; rw [mul_comm]; exact Complex.sin_nat_mul_pi p
  have hfp : f (p : ℂ) = (k : ℂ) * (Real.pi : ℂ) := by
    dsimp [f]
    have hG : Complex.Gamma (p : ℂ) = ((p - 1).factorial : ℂ) := by
      have : (p : ℂ) = ((p - 1 : ℕ) : ℂ) + 1 := by norm_cast; omega
      rw [this, Complex.Gamma_nat_eq_factorial]
    rw [hG]
    have hkC : ((p - 1).factorial : ℂ) + 1 = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
    rw [hkC]
    field_simp [hp_ne]
  have hhp : h (p : ℂ) = 0 := by
    dsimp [h]; rw [hfp]; exact Complex.sin_nat_mul_pi k
  -- Derivatives at p
  have hdg : deriv g (p : ℂ) = (-1 : ℂ) ^ p * (Real.pi : ℂ) := by
    have hd : HasDerivAt g (Complex.cos ((Real.pi : ℂ) * (p : ℂ)) * (Real.pi : ℂ)) (p : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) (p : ℂ) := by
        simpa using (hasDerivAt_id (p : ℂ)).const_mul (Real.pi : ℂ)
      exact (Complex.hasDerivAt_sin _).comp (p : ℂ) h1
    rw [hd.deriv, mul_comm (Real.pi : ℂ) (p : ℂ), ccos_nat_mul_pi]
  have hdh : deriv h (p : ℂ) = (-1 : ℂ) ^ k * deriv f (p : ℂ) := by
    have hd : HasDerivAt h (Complex.cos (f (p : ℂ)) * deriv f (p : ℂ)) (p : ℂ) :=
      (Complex.hasDerivAt_sin (f (p : ℂ))).comp (p : ℂ) hf_ana.differentiableAt.hasDerivAt
    rw [hd.deriv, hfp, ccos_nat_mul_pi]
  -- Show (deriv f p).im = 0 because f maps ℝ to ℝ!
  have hdf_im : (deriv f (p : ℂ)).im = 0 := by
    have hf_real : ∀ x : ℝ, (f (x : ℂ)).im = 0 := by
      intro x
      dsimp [f]
      rw [Complex.Gamma_ofReal]
      have hcast : (Real.pi : ℂ) * ((Real.Gamma x : ℂ) + 1) / (x : ℂ) =
          ((Real.pi * (Real.Gamma x + 1) / x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_im]
    have hd_f : HasDerivAt f (deriv f (p : ℂ)) ((p : ℝ) : ℂ) := by
      simpa using hf_ana.differentiableAt.hasDerivAt
    have hd_comp : HasDerivAt (fun x : ℝ => f (x : ℂ)) (deriv f (p : ℂ)) (p : ℝ) :=
      hd_f.comp_ofReal
    have hd_im : HasDerivAt (fun x : ℝ => (f (x : ℂ)).im) (deriv f (p : ℂ)).im (p : ℝ) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (p : ℝ) hd_comp
    have hzero : (fun x : ℝ => (f (x : ℂ)).im) = fun _ => (0 : ℝ) := funext hf_real
    rw [hzero] at hd_im
    exact hd_im.unique (hasDerivAt_const (p : ℝ) (0 : ℝ))
  -- Factor P(z) = (z - p) * ((z - p) * Q(z)) using dslope!
  let g₁ : ℂ → ℂ := dslope g (p : ℂ)
  let h₁ : ℂ → ℂ := dslope h (p : ℂ)
  let Q : ℂ → ℂ := fun z => g₁ z ^ 2 + h₁ z ^ 2
  have hg₁_ana : AnalyticAt ℂ g₁ (p : ℂ) :=
    ((Complex.differentiableOn_dslope (hU_open.mem_nhds hpU)).mpr hg_diff).analyticAt
      (hU_open.mem_nhds hpU)
  have hh₁_ana : AnalyticAt ℂ h₁ (p : ℂ) :=
    ((Complex.differentiableOn_dslope (hU_open.mem_nhds hpU)).mpr hh_diff).analyticAt
      (hU_open.mem_nhds hpU)
  have hQ_ana : AnalyticAt ℂ Q (p : ℂ) := (hg₁_ana.pow 2).add (hh₁_ana.pow 2)
  have hP_eq : OMA.S_mo_155841.P = fun z => (z - (p : ℂ)) * ((z - (p : ℂ)) * Q z) := by
    ext z
    have hgz : g z = (z - (p : ℂ)) * g₁ z := by
      have := sub_smul_dslope g (p : ℂ) z
      rw [hgp, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hhz : h z = (z - (p : ℂ)) * h₁ z := by
      have := sub_smul_dslope h (p : ℂ) z
      rw [hhp, sub_zero, smul_eq_mul] at this
      exact this.symm
    change g z ^ 2 + h z ^ 2 = (z - (p : ℂ)) * ((z - (p : ℂ)) * (g₁ z ^ 2 + h₁ z ^ 2))
    rw [hgz, hhz]
    ring
  -- Q(p) = π^2 + (deriv f p)^2 has strictly positive real part, hence Q(p) ≠ 0!
  have hQp_ne : Q (p : ℂ) ≠ 0 := by
    have hg₁p : g₁ (p : ℂ) = (-1 : ℂ) ^ p * (Real.pi : ℂ) := by
      dsimp [g₁]; rw [dslope_same, hdg]
    have hh₁p : h₁ (p : ℂ) = (-1 : ℂ) ^ k * deriv f (p : ℂ) := by
      dsimp [h₁]; rw [dslope_same, hdh]
    have hQp : Q (p : ℂ) = (Real.pi : ℂ) ^ 2 + (deriv f (p : ℂ)) ^ 2 := by
      dsimp [Q]
      rw [hg₁p, hh₁p, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h1 : (-1 : ℂ) ^ (p * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      have h2 : (-1 : ℂ) ^ (k * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [h1, h2, one_mul, one_mul]
    intro h0
    have hre := congrArg Complex.re h0
    rw [hQp, Complex.add_re, sq, sq, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hdf_im] at hre
    simp only [mul_zero, sub_zero, Complex.zero_re] at hre
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  -- Compute analyticOrderAt P p = 2
  rw [hP_eq]
  have hsub_ana : AnalyticAt ℂ (fun z : ℂ => z - (p : ℂ)) (p : ℂ) :=
    analyticAt_id.sub analyticAt_const
  change analyticOrderAt ((fun z : ℂ => z - (p : ℂ)) * ((fun z : ℂ => z - (p : ℂ)) * Q)) (p : ℂ) = 2
  rw [analyticOrderAt_mul hsub_ana (hsub_ana.mul hQ_ana),
    analyticOrderAt_mul hsub_ana hQ_ana]
  have hQ_ord : analyticOrderAt Q (p : ℂ) = 0 :=
    hQ_ana.analyticOrderAt_eq_zero.mpr hQp_ne
  have hsub_ord : analyticOrderAt (fun z : ℂ => z - (p : ℂ)) (p : ℂ) = 1 :=
    analyticOrderAt_id_sub_const_self
  rw [hsub_ord, hQ_ord]
  norm_num
