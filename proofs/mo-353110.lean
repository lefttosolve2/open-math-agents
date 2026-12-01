import OMAStatements.S_mo_353110

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Mo353110Aux

open Complex MeasureTheory intervalIntegral

private lemma norm_exp_neg_mul_I (θ : ℝ) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
  have h : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma one_sub_mul_exp_ne_zero {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    1 - a * Complex.exp (-(θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 : a * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := sub_eq_zero.mp h |>.symm
  have h2 : ‖a * Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, norm_exp_neg_mul_I, mul_one] at h2
  linarith

private lemma integral_exp_neg_nat_succ_mul_I (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ)) = 0 := by
  set c : ℂ := -((n + 1 : ℕ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    simp only [c, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, or_false]
    exact_mod_cast Nat.succ_ne_zero n
  rw [integral_exp_mul_complex hc]
  have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq : c * ((2 * Real.pi : ℝ) : ℂ) = -(((n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      simp only [c]; push_cast; ring
    rw [heq, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [h2pi, h0, sub_self, zero_div]

private lemma integral_log_norm_one_sub_mul_exp (a : ℂ) (ha : ‖a‖ < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖1 - a * Complex.exp (-(θ : ℂ) * Complex.I)‖ = 0 := by
  let G : ℕ → ℝ → ℂ := fun n θ =>
    (a * Complex.exp (-(θ : ℂ) * Complex.I)) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)
  let F : ℕ → ℝ → ℝ := fun n θ => (G n θ).re
  have hG_cont : ∀ n, Continuous (G n) := fun n => by
    dsimp [G]
    fun_prop
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
    fun n => (Complex.continuous_re.comp (hG_cont n)).aestronglyMeasurable
  have h_bound : ∀ n, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      ‖F n θ‖ ≤ ‖a‖ ^ (n + 1) := by
    intro n
    refine ae_of_all _ fun θ _ => ?_
    have h1 : ‖F n θ‖ ≤ ‖G n θ‖ := by
      simpa [F, Real.norm_eq_abs] using Complex.abs_re_le_norm (G n θ)
    have h2 : ‖G n θ‖ = ‖a‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
      simp only [G, norm_div, norm_pow, norm_mul, norm_exp_neg_mul_I, mul_one,
        Complex.norm_natCast]
    have h3 : ‖a‖ ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ≤ ‖a‖ ^ (n + 1) := by
      apply div_le_self (pow_nonneg (norm_nonneg a) _)
      exact_mod_cast Nat.succ_pos n
    exact h1.trans (h2 ▸ h3)
  have h_summable : Summable (fun n : ℕ => ‖a‖ ^ (n + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg a) ha).comp_injective Nat.succ_injective
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      HasSum (fun n => F n θ) (-Real.log ‖1 - a * Complex.exp (-(θ : ℂ) * Complex.I)‖) := by
    refine ae_of_all _ fun θ _ => ?_
    have hz : ‖a * Complex.exp (-(θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, norm_exp_neg_mul_I, mul_one]
      exact ha
    have hC := Complex.hasSum_taylorSeries_neg_log' hz
    have hR := Complex.reCLM.hasSum hC
    convert hR using 1
    · ext n
      simp [F, G]
    · simp [Complex.log_re]
  have h_hasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n (_ : ℝ) => ‖a‖ ^ (n + 1))
    hF_meas h_bound
    (ae_of_all _ fun _ _ => h_summable)
    intervalIntegrable_const
    h_lim
  have h_each_zero : ∀ n : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ = 0 := by
    intro n
    have hG_int : IntervalIntegrable (G n) volume (0 : ℝ) (2 * Real.pi) :=
      (hG_cont n).intervalIntegrable _ _
    have hre : ∫ θ in (0 : ℝ)..(2 * Real.pi), F n θ =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), G n θ).re :=
      Complex.reCLM.intervalIntegral_comp_comm hG_int
    rw [hre]
    have hG_eq : ∀ θ : ℝ, G n θ =
        (a ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) *
          Complex.exp (-((n + 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ)) := by
      intro θ
      simp only [G, mul_pow, ← Complex.exp_nat_mul]
      have hexp : ((n + 1 : ℕ) : ℂ) * (-(θ : ℂ) * Complex.I) =
          -((n + 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ) := by ring
      rw [hexp]
      ring
    simp_rw [hG_eq]
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_nat_succ_mul_I, mul_zero,
      Complex.zero_re]
  simp_rw [h_each_zero] at h_hasSum
  have hneg : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      -Real.log ‖1 - a * Complex.exp (-(θ : ℂ) * Complex.I)‖ = 0 :=
    h_hasSum.unique hasSum_zero
  rw [intervalIntegral.integral_neg, neg_eq_zero] at hneg
  exact hneg

private lemma norm_root_lt_one {w c a₁ a₂ : ℂ} {p : ℝ}
    (hw : ‖w‖ < 1) (hp : |p| < 1)
    (hc : c = w + (p : ℂ) * starRingEnd ℂ w)
    (hsum : a₁ + a₂ = c) (hmul : a₁ * a₂ = (p : ℂ)) :
    ‖a₁‖ < 1 := by
  by_contra hlt
  have hge : 1 ≤ ‖a₁‖ := not_lt.mp hlt
  have hp1 : 0 < 1 - |p| := by linarith
  have hp2 : 0 < 1 - p ^ 2 := by nlinarith [sq_abs p, abs_nonneg p]
  have hprod : ‖a₁‖ * ‖a₂‖ = |p| := by
    rw [← norm_mul, hmul, Complex.norm_real, Real.norm_eq_abs]
  have ha2_lt : ‖a₂‖ < 1 := by nlinarith [norm_nonneg a₂]
  have hcw : c - (p : ℂ) * starRingEnd ℂ c = ((1 - p ^ 2 : ℝ) : ℂ) * w := by
    rw [hc, map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    ring
  have hnorm_lt : ‖c - (p : ℂ) * starRingEnd ℂ c‖ < 1 - p ^ 2 := by
    rw [hcw, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp2]
    nlinarith
  have hca : c - (p : ℂ) * starRingEnd ℂ c =
      a₁ * ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ) - a₂ * ((‖a₁‖ ^ 2 - 1 : ℝ) : ℂ) := by
    have h1 : a₁ * starRingEnd ℂ a₁ = ((‖a₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : a₂ * starRingEnd ℂ a₂ = ((‖a₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hsum, ← hmul, map_add]
    calc (a₁ + a₂) - a₁ * a₂ * (starRingEnd ℂ a₁ + starRingEnd ℂ a₂)
        = a₁ * (1 - a₂ * starRingEnd ℂ a₂) - a₂ * (a₁ * starRingEnd ℂ a₁ - 1) := by ring
      _ = a₁ * ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ) - a₂ * ((‖a₁‖ ^ 2 - 1 : ℝ) : ℂ) := by
          rw [h1, h2]; push_cast; ring
  have hnorm_ge : (‖a₁‖ + ‖a₂‖) * (1 - |p|) ≤ ‖c - (p : ℂ) * starRingEnd ℂ c‖ := by
    rw [hca]
    have hrev := norm_sub_norm_le
      (a₁ * ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ)) (a₂ * ((‖a₁‖ ^ 2 - 1 : ℝ) : ℂ))
    have hnn1 : 0 ≤ 1 - ‖a₂‖ ^ 2 := by nlinarith [norm_nonneg a₂]
    have hnn2 : 0 ≤ ‖a₁‖ ^ 2 - 1 := by nlinarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2] at hrev
    have hid : ‖a₁‖ * (1 - ‖a₂‖ ^ 2) - ‖a₂‖ * (‖a₁‖ ^ 2 - 1) = (‖a₁‖ + ‖a₂‖) * (1 - |p|) := by
      nlinarith [hprod]
    linarith
  have hsum_ge : 1 + |p| ≤ ‖a₁‖ + ‖a₂‖ := by
    have hquad : 0 ≤ (‖a₁‖ - 1) * (‖a₁‖ - |p|) := by nlinarith
    nlinarith [hprod]
  have hfinal : 1 - p ^ 2 ≤ (‖a₁‖ + ‖a₂‖) * (1 - |p|) := by
    have : 1 - p ^ 2 = (1 + |p|) * (1 - |p|) := by nlinarith [sq_abs p]
    rw [this]
    exact mul_le_mul_of_nonneg_right hsum_ge hp1.le
  linarith

private lemma integrand_eq {r α p θ : ℝ} {w c a₁ a₂ : ℂ}
    (hw : w = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hc : c = w + (p : ℂ) * starRingEnd ℂ w)
    (hsum : a₁ + a₂ = c) (hmul : a₁ * a₂ = (p : ℂ))
    (ha₁ : ‖a₁‖ < 1) (ha₂ : ‖a₂‖ < 1) :
    OMA.S_mo_353110.f r α p θ =
      2 * Real.log ‖1 - a₁ * Complex.exp (-(θ : ℂ) * Complex.I)‖ +
      2 * Real.log ‖1 - a₂ * Complex.exp (-(θ : ℂ) * Complex.I)‖ := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set ζ : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  set u : ℂ := (w - z) + (p : ℂ) * starRingEnd ℂ (w - z)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz_mul_ζ : z * ζ = 1 := by
    simp only [z, ζ, ← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + (-(θ : ℂ) * Complex.I) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hz_conj : starRingEnd ℂ z = ζ := by
    have h1 : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      simp
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hz_ne (h1.trans hz_mul_ζ.symm)
  have hu_re : u.re = (r * Real.cos α - Real.cos θ) * (1 + p) := by
    have hw_re : w.re = r * Real.cos α := by
      rw [hw, Complex.exp_mul_I]
      simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hz_re : z.re = Real.cos θ := by
      simp only [z, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    simp only [u, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hw_re, hz_re]
    ring
  have hu_im : u.im = (r * Real.sin α - Real.sin θ) * (1 - p) := by
    have hw_im : w.im = r * Real.sin α := by
      rw [hw, Complex.exp_mul_I]
      simp [Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    have hz_im : z.im = Real.sin θ := by
      simp only [z, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    simp only [u, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, hw_im, hz_im]
    ring
  have hsq : (r * Real.sin α - Real.sin θ) ^ 2 * (1 - p) ^ 2 +
      (r * Real.cos α - Real.cos θ) ^ 2 * (1 + p) ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hu_re, hu_im]
    ring
  have hu_fac : u = (-z) * ((1 - a₁ * ζ) * (1 - a₂ * ζ)) := by
    have hu1 : u = c - z - (p : ℂ) * ζ := by
      simp only [u, hc, map_sub, hz_conj]
      ring
    rw [hu1, ← hsum, ← hmul]
    calc a₁ + a₂ - z - a₁ * a₂ * ζ
        = -z + (a₁ + a₂) * (z * ζ) - a₁ * a₂ * (z * ζ) * ζ := by rw [hz_mul_ζ]; ring
      _ = (-z) * ((1 - a₁ * ζ) * (1 - a₂ * ζ)) := by ring
  have hnorm_u : ‖u‖ = ‖1 - a₁ * ζ‖ * ‖1 - a₂ * ζ‖ := by
    rw [hu_fac, norm_mul, norm_neg, hz_norm, one_mul, norm_mul]
  have hne1 : ‖1 - a₁ * ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_mul_exp_ne_zero ha₁ θ)
  have hne2 : ‖1 - a₂ * ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_mul_exp_ne_zero ha₂ θ)
  unfold OMA.S_mo_353110.f
  rw [hsq, hnorm_u, Real.log_pow, Real.log_mul hne1 hne2]
  push_cast
  ring

end OMA.Mo353110Aux

theorem OMA.solution : type_of% @OMA.S_mo_353110.main := by
  intro r α p hr hp
  set w : ℂ := (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
  set c : ℂ := w + (p : ℂ) * starRingEnd ℂ w
  have hw : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4 * (p : ℂ)) (by norm_num : 0 < 2)
  set a₁ : ℂ := (c + s) / 2
  set a₂ : ℂ := (c - s) / 2
  have hsum : a₁ + a₂ = c := by simp only [a₁, a₂]; ring
  have hmul : a₁ * a₂ = (p : ℂ) := by
    simp only [a₁, a₂]
    calc (c + s) / 2 * ((c - s) / 2) = (c ^ 2 - s ^ 2) / 4 := by ring
      _ = (c ^ 2 - (c ^ 2 - 4 * (p : ℂ))) / 4 := by rw [hs]
      _ = (p : ℂ) := by ring
  have ha₁ : ‖a₁‖ < 1 :=
    OMA.Mo353110Aux.norm_root_lt_one hw hp rfl hsum hmul
  have ha₂ : ‖a₂‖ < 1 :=
    OMA.Mo353110Aux.norm_root_lt_one hw hp rfl (add_comm a₁ a₂ ▸ hsum) (mul_comm a₁ a₂ ▸ hmul)
  have heq : ∀ θ : ℝ, OMA.S_mo_353110.f r α p θ =
      2 * Real.log ‖1 - a₁ * Complex.exp (-(θ : ℂ) * Complex.I)‖ +
      2 * Real.log ‖1 - a₂ * Complex.exp (-(θ : ℂ) * Complex.I)‖ :=
    fun θ => OMA.Mo353110Aux.integrand_eq rfl rfl hsum hmul ha₁ ha₂
  simp_rw [heq]
  have hint : ∀ a : ℂ, ‖a‖ < 1 →
      IntervalIntegrable (fun θ : ℝ => 2 * Real.log ‖1 - a * Complex.exp (-(θ : ℂ) * Complex.I)‖)
        MeasureTheory.volume (0 : ℝ) (2 * Real.pi) := by
    intro a ha
    refine (Continuous.mul continuous_const (Continuous.log ?_ ?_)).intervalIntegrable _ _
    · fun_prop
    · intro θ
      exact norm_ne_zero_iff.mpr (OMA.Mo353110Aux.one_sub_mul_exp_ne_zero ha θ)
  rw [intervalIntegral.integral_add (hint a₁ ha₁) (hint a₂ ha₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    OMA.Mo353110Aux.integral_log_norm_one_sub_mul_exp a₁ ha₁,
    OMA.Mo353110Aux.integral_log_norm_one_sub_mul_exp a₂ ha₂]
  ring
