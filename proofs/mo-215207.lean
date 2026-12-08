import OMAStatements.S_mo_215207

open OMA.S_mo_215207 PowerSeries

lemma hasSubst_of_germ {h : ℂ⟦X⟧} (hh : constantCoeff h = 0) : HasSubst h :=
  HasSubst.of_constantCoeff_zero' hh

lemma const_subst {f h : ℂ⟦X⟧} (hh : constantCoeff h = 0) :
    constantCoeff (f.subst h) = constantCoeff f := by
  have h1 := constantCoeff_subst (hasSubst_of_germ hh) f
  have h2 : constantCoeff (f.subst h) = MvPowerSeries.constantCoeff (f.subst h) := rfl
  rw [h2, h1, finsum_eq_single _ 0]
  · simp
  · intro d hd
    have : constantCoeff (h ^ d) = 0 := by rw [map_pow, hh, zero_pow hd]
    have h3 : MvPowerSeries.constantCoeff (h ^ d) = 0 := this
    simp [h3]

lemma eq_of_deriv {a b : ℂ⟦X⟧} (h0 : constantCoeff a = constantCoeff b)
    (hd : d⁄dX ℂ a = d⁄dX ℂ b) : a = b := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have := congrArg (coeff n) hd
    rw [coeff_derivative, coeff_derivative] at this
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_right_cancel₀ hn this

lemma deriv_log_mul : d⁄dX ℂ (log ℂ) * (1 + X) = 1 := by
  rw [deriv_log]
  ext n
  rw [mul_add, mul_one, map_add, mul_comm _ X]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [coeff_mk, coeff_one]
    rw [pow_succ]
    simp

lemma subst_one' {a : ℂ⟦X⟧} : (1 : ℂ⟦X⟧).subst a = 1 := by
  have h := subst_C (a := a) (1 : ℂ)
  rw [map_one] at h
  rw [h]
  exact map_one _

lemma logOf_deriv {f : ℂ⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX ℂ (logOf f) = d⁄dX ℂ f := by
  have hs : HasSubst (f - 1) := hasSubst_of_germ (by simp [hf])
  have key : (d⁄dX ℂ (log ℂ)).subst (f - 1) * f = 1 := by
    have := congrArg (subst (f - 1)) deriv_log_mul
    rw [subst_mul hs, subst_add hs, subst_X hs, subst_one'] at this
    simpa using this
  rw [logOf_eq, derivative_subst hs]
  have : d⁄dX ℂ (f - 1) = d⁄dX ℂ f := by simp
  rw [this]
  calc f * ((d⁄dX ℂ (log ℂ)).subst (f - 1) * d⁄dX ℂ f)
      = ((d⁄dX ℂ (log ℂ)).subst (f - 1) * f) * d⁄dX ℂ f := by ring
    _ = d⁄dX ℂ f := by rw [key, one_mul]

lemma logOf_mul {f g : ℂ⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by rw [map_mul, hf, hg, one_mul]
  have c1 : constantCoeff (logOf (f * g)) = 0 := constantCoeff_logOf hfg
  have c2 : constantCoeff (logOf f + logOf g) = 0 := by
    rw [map_add, constantCoeff_logOf hf, constantCoeff_logOf hg, add_zero]
  apply eq_of_deriv (by rw [c1, c2])
  have e1 := logOf_deriv hfg
  have e2 := logOf_deriv hf
  have e3 := logOf_deriv hg
  have hne : f * g ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    rw [hfg] at this
    simp at this
  apply mul_left_cancel₀ hne
  rw [e1, map_add, mul_add]
  have : f * g * d⁄dX ℂ (logOf f) = g * (f * d⁄dX ℂ (logOf f)) := by ring
  have h' : f * g * d⁄dX ℂ (logOf g) = f * (g * d⁄dX ℂ (logOf g)) := by ring
  rw [this, h', e2, e3, Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

lemma logOf_subst {f h : ℂ⟦X⟧} (hf : constantCoeff f = 1) (hh : constantCoeff h = 0) :
    logOf (f.subst h) = (logOf f).subst h := by
  have hs : HasSubst (f - 1) := hasSubst_of_germ (by simp [hf])
  have hb : HasSubst h := hasSubst_of_germ hh
  rw [logOf_eq, logOf_eq, subst_comp_subst_apply hs hb, subst_sub hb, subst_one']

lemma subst_C' {a : ℂ⟦X⟧} (r : ℂ) : (C r).subst a = C r := subst_C r

lemma const_deriv (h : ℂ⟦X⟧) : constantCoeff (d⁄dX ℂ h) = coeff 1 h := by
  have := coeff_derivative h 0
  simpa using this

lemma coeff_one_subst {h1 h2 : ℂ⟦X⟧} (hh : constantCoeff h1 = 0) :
    coeff 1 (h2.subst h1) = coeff 1 h2 * coeff 1 h1 := by
  rw [← const_deriv, derivative_subst (hasSubst_of_germ hh), map_mul, const_subst hh,
    const_deriv, const_deriv]

noncomputable def beta1 (h : ℂ⟦X⟧) : ℂ⟦X⟧ := logOf (d⁄dX ℂ h * C (coeff 1 h)⁻¹)

lemma const_norm {h : ℂ⟦X⟧} (hh : coeff 1 h ≠ 0) :
    constantCoeff (d⁄dX ℂ h * C (coeff 1 h)⁻¹) = 1 := by
  rw [map_mul, const_deriv]
  simp [hh]

lemma beta1_cocycle {h1 h2 : ℂ⟦X⟧} (g1 : IsGerm h1) (g2 : IsGerm h2) :
    beta1 (h2.subst h1) = beta1 h1 + (beta1 h2).subst h1 := by
  have hs := hasSubst_of_germ g1.1
  have e : d⁄dX ℂ (h2.subst h1) * C (coeff 1 (h2.subst h1))⁻¹ =
      (d⁄dX ℂ h2 * C (coeff 1 h2)⁻¹).subst h1 * (d⁄dX ℂ h1 * C (coeff 1 h1)⁻¹) := by
    rw [coeff_one_subst g1.1, derivative_subst hs, subst_mul hs, subst_C', mul_inv, map_mul]
    ring
  unfold beta1
  rw [e, logOf_mul, logOf_subst (const_norm g2.2) g1.1, add_comm]
  · rw [const_subst g1.1]
    exact const_norm g2.2
  · exact const_norm g1.2

lemma logOf_lin (r : ℂ) :
    coeff 1 (logOf (1 + C r * X : ℂ⟦X⟧)) = r ∧ coeff 2 (logOf (1 + C r * X : ℂ⟦X⟧)) = -(r ^ 2) / 2 := by
  have hc : constantCoeff (1 + C r * X : ℂ⟦X⟧) = 1 := by simp
  have h := logOf_deriv hc
  have hD : d⁄dX ℂ (1 + C r * X : ℂ⟦X⟧) = C r := by simp
  rw [hD] at h
  set P := d⁄dX ℂ (logOf (1 + C r * X : ℂ⟦X⟧)) with hP
  have hh : (1 + C r * X : ℂ⟦X⟧) * P = P + C r * (X * P) := by ring
  rw [hh] at h
  have e0 := congrArg (coeff 0) h
  have e1 := congrArg (coeff 1) h
  have c1 := coeff_derivative (logOf (1 + C r * X : ℂ⟦X⟧)) 0
  have c2 := coeff_derivative (logOf (1 + C r * X : ℂ⟦X⟧)) 1
  rw [← hP] at c1 c2
  simp only [map_add, coeff_C_mul, coeff_zero_X_mul, coeff_succ_X_mul, coeff_C] at e0 e1
  norm_num at e0 e1 c1 c2
  constructor
  · rw [← c1]; simpa using e0
  · have : coeff 1 P = -(r ^ 2) := by
      rw [e0] at e1
      linear_combination e1
    rw [this] at c2
    linear_combination (-1 / 2 : ℂ) * c2

lemma coeff_two_subst {g h : ℂ⟦X⟧} (hc : constantCoeff h = 0) (h1 : coeff 1 h = 1) :
    coeff 2 (g.subst h) = coeff 2 g + coeff 1 g * coeff 2 h := by
  have e := coeff_derivative (g.subst h) 1
  rw [derivative_subst (hasSubst_of_germ hc)] at e
  have hA1 : coeff 1 ((d⁄dX ℂ g).subst h) = coeff 2 g * 2 := by
    rw [coeff_one_subst hc, h1, mul_one, coeff_derivative]
    norm_num
  have hA0 : constantCoeff ((d⁄dX ℂ g).subst h) = coeff 1 g := by
    rw [const_subst hc, const_deriv]
  have hB1 : coeff 1 (d⁄dX ℂ h) = coeff 2 h * 2 := by
    rw [coeff_derivative]; norm_num
  have hB0 : constantCoeff (d⁄dX ℂ h) = 1 := by rw [const_deriv, h1]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ] at e
  simp only [Finset.HasAntidiagonal.antidiagonal_zero, zero_add,
    coeff_zero_eq_constantCoeff_apply] at e
  simp at e
  rw [hA0, hB1, hA1, hB0] at e
  norm_num at e
  linear_combination (-1 / 2 : ℂ) * e

noncomputable def hb (b : ℂ) : ℂ⟦X⟧ := X + C b * X ^ 2

lemma hb_germ (b : ℂ) : IsGerm (hb b) := by
  refine ⟨by simp [hb], ?_⟩
  simp [hb, coeff_X, coeff_C_mul, coeff_X_pow]

lemma hb_coeff2 (b : ℂ) : coeff 2 (hb b) = b := by
  simp [hb, coeff_X, coeff_C_mul, coeff_X_pow]

lemma hb_coeff1 (b : ℂ) : coeff 1 (hb b) = 1 := by
  simp [hb, coeff_X, coeff_C_mul, coeff_X_pow]

lemma hb_const (b : ℂ) : constantCoeff (hb b) = 0 := by simp [hb]

lemma beta1_hb (b : ℂ) : beta1 (hb b) = logOf (1 + C (2 * b) * X) := by
  unfold beta1
  rw [hb_coeff1]
  congr 1
  have : d⁄dX ℂ (hb b) = 1 + C (2 * b) * X := by
    simp [hb]
    rw [show (C 2 : ℂ⟦X⟧) = 2 from map_ofNat C 2]
    ring
  simp [this]

lemma normQuot_hb (b : ℂ) : normQuot (hb b) = 1 + C b * X := by
  ext n
  unfold normQuot
  rw [coeff_mk, hb_coeff1]
  rcases n with _ | _ | n
  · simp [hb]
  · simp [hb_coeff2]
  · simp [hb, coeff_X, coeff_C_mul, coeff_X_pow, coeff_one]

lemma main_coeffs (l : ℂ → ℂ) (c : ℂ) (g : ℂ⟦X⟧) (b : ℂ)
    (H : beta1 (hb b) = c • askerCocycle l (hb b) + (g.subst (hb b) - g)) :
    2 * b = c * b ∧ -(2 * b ^ 2) = c * (-(b ^ 2) / 2) + coeff 1 g * b := by
  have e1 := congrArg (coeff 1) H
  have e2 := congrArg (coeff 2) H
  rw [beta1_hb] at e1 e2
  have hl := logOf_lin (2 * b)
  have hl2 := logOf_lin b
  have hc := hb_const b
  have k1 := coeff_one_subst (h2 := g) hc
  have k2 := coeff_two_subst (g := g) hc (hb_coeff1 b)
  unfold askerCocycle at e1 e2
  rw [normQuot_hb, hb_coeff1] at e1 e2
  simp only [map_add, map_sub, coeff_smul, coeff_C, smul_eq_mul] at e1 e2
  rw [hl.1, hl2.1, k1, hb_coeff1] at e1
  rw [hl.2, hl2.2, k2, hb_coeff2] at e2
  constructor
  · rw [if_neg one_ne_zero] at e1
    linear_combination e1
  · rw [if_neg two_ne_zero] at e2
    linear_combination e2

theorem OMA.solution : type_of% @OMA.S_mo_215207.main := by
  refine ⟨beta1, fun h1 h2 g1 g2 => beta1_cocycle g1 g2, ?_⟩
  intro l c g
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, a2⟩ := main_coeffs l c g 1 (hcon _ (hb_germ 1))
  obtain ⟨b1, b2⟩ := main_coeffs l c g 2 (hcon _ (hb_germ 2))
  have hc : c = 2 := by linear_combination (-1 : ℂ) * a1
  subst hc
  have e1 : coeff 1 g = -1 := by linear_combination (-1 : ℂ) * a2
  have e2 : coeff 1 g = -2 := by linear_combination (-1 / 2 : ℂ) * b2 + 0 * b1
  have : (-1 : ℂ) = -2 := e1.symm.trans e2
  norm_num at this
