import OMAStatements.S_mo_155841

open Filter
open scoped Topology ComplexConjugate

private lemma factor_analytic_zero {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hz : f a = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = deriv f a ∧
      ∀ᶠ z in 𝓝 a, f z = (z - a) * g z := by
  have horder : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f a := by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero, hf.analyticOrderAt_ne_zero]
    exact hz
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt hf).mp horder
  have heq : f =ᶠ[𝓝 a] fun z => (z - a) * g z := by
    change ∀ᶠ z in 𝓝 a, f z = (z - a) * g z
    simpa only [pow_one, smul_eq_mul] using hfg
  have hd : HasDerivAt (fun z => (z - a) * g z) (g a) a := by
    simpa only [sub_self, zero_mul, add_zero, one_mul] using
      ((hasDerivAt_id' a).sub_const a).fun_mul hg.differentiableAt.hasDerivAt
  exact ⟨g, hg, (hd.congr_of_eventuallyEq heq).deriv.symm, heq⟩

private lemma real_derivative_of_conj {f : ℂ → ℂ} {p : ℕ}
    (hf : DifferentiableAt ℂ f (p : ℂ))
    (hc : ∀ z, f (conj z) = conj (f z)) :
    ∃ r : ℝ, deriv f (p : ℂ) = (r : ℂ) := by
  apply Complex.conj_eq_iff_real.mp
  have heq : (conj ∘ f ∘ conj) = f := by
    funext z
    simp [Function.comp_def, hc]
  have hd := hf.hasDerivAt.conj_conj
  rw [heq, Complex.conj_natCast] at hd
  exact hd.unique hf.hasDerivAt

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let f : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * z)
  let g : ℂ → ℂ := fun z => Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  have hf0 : f (p : ℂ) = 0 := by
    simpa only [f, mul_comm] using Complex.sin_nat_mul_pi p
  have hWilson : p ∣ Nat.factorial (p - 1) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp, neg_add_cancel]
  obtain ⟨k, hk⟩ := hWilson
  have hGamma : Complex.Gamma (p : ℂ) = (Nat.factorial (p - 1) : ℂ) := by
    have hcast : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.succ_le_of_lt hp.pos)
    rw [← hcast, Complex.Gamma_nat_eq_factorial]
  have hg0 : g (p : ℂ) = 0 := by
    have hkC : (Nat.factorial (p - 1) : ℂ) + 1 = (p : ℂ) * (k : ℂ) := by
      exact_mod_cast hk
    have harg : (Real.pi : ℂ) * (Complex.Gamma (p : ℂ) + 1) / (p : ℂ) =
        (k : ℂ) * (Real.pi : ℂ) := by
      rw [hGamma, hkC, mul_comm (p : ℂ) (k : ℂ), ← mul_assoc,
        mul_div_cancel_right₀ _ hpC, mul_comm]
    simpa only [g, harg] using Complex.sin_nat_mul_pi k
  have hGammaAnalytic : AnalyticAt ℂ Complex.Gamma (p : ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hmem : (p : ℂ) ∈ {z : ℂ | 0 < z.re} := by
      change 0 < (p : ℂ).re
      rw [Complex.natCast_re]
      exact_mod_cast hp.pos
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hmem] with z hz
    refine Complex.differentiableAt_Gamma z fun m he => ?_
    change 0 < z.re at hz
    rw [he, Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity))) hz
  have hf : AnalyticAt ℂ f (p : ℂ) := by
    dsimp [f]
    fun_prop
  have hg : AnalyticAt ℂ g (p : ℂ) := by
    dsimp [g]
    fun_prop (disch := assumption)
  have hfd : deriv f (p : ℂ) ≠ 0 := by
    have hd : deriv f (p : ℂ) =
        Complex.cos ((Real.pi : ℂ) * (p : ℂ)) * (Real.pi : ℂ) := by
      simpa only [f, mul_one] using
        ((hasDerivAt_id' (p : ℂ)).const_mul (Real.pi : ℂ)).csin.deriv
    rw [hd]
    apply mul_ne_zero
    · intro hc
      have ht := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (p : ℂ))
      change f (p : ℂ) ^ 2 + Complex.cos ((Real.pi : ℂ) * (p : ℂ)) ^ 2 = 1 at ht
      simp [hf0, hc] at ht
    · exact_mod_cast Real.pi_ne_zero
  obtain ⟨u, hu⟩ := real_derivative_of_conj hf.differentiableAt (by
    intro z
    simp only [f, ← Complex.sin_conj, map_mul, Complex.conj_ofReal])
  obtain ⟨v, hv⟩ := real_derivative_of_conj hg.differentiableAt (by
    intro z
    simp only [g, ← Complex.sin_conj, map_div₀, map_mul, map_add, map_one,
      Complex.conj_ofReal, Complex.Gamma_conj])
  have hu0 : u ≠ 0 := by
    intro h
    apply hfd
    simp [hu, h]
  obtain ⟨F, hFa, hFval, hF⟩ := factor_analytic_zero hf hf0
  obtain ⟨G, hGa, hGval, hG⟩ := factor_analytic_zero hg hg0
  have hP : AnalyticAt ℂ OMA.S_mo_155841.P (p : ℂ) := (hf.pow 2).add (hg.pow 2)
  refine (hP.analyticOrderAt_eq_natCast (n := 2)).mpr
    ⟨fun z => F z ^ 2 + G z ^ 2, (hFa.pow 2).add (hGa.pow 2), ?_, ?_⟩
  · change F (p : ℂ) ^ 2 + G (p : ℂ) ^ 2 ≠ 0
    rw [hFval, hGval, hu, hv, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu0) (sq_nonneg v)).ne'
  · filter_upwards [hF, hG] with z hzF hzG
    change f z ^ 2 + g z ^ 2 = (z - (p : ℂ)) ^ 2 • (F z ^ 2 + G z ^ 2)
    rw [hzF, hzG, smul_eq_mul]
    ring
