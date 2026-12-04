import OMAStatements.S_mo_153104

open MeasureTheory Set Filter Complex Real
open scoped Topology Interval

namespace MO153104Proof

private lemma norm_gamma_half_add_mul_I (y : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℝ) + y * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have h1z : 1 - z = starRingEnd ℂ z := by
    apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  have hconj : Complex.Gamma (1 - z) = starRingEnd ℂ (Complex.Gamma z) := by
    rw [h1z, Complex.Gamma_conj]
  have hnorm_sq : ‖Complex.Gamma z * Complex.Gamma (1 - z)‖ = ‖Complex.Gamma z‖ ^ 2 := by
    rw [hconj, norm_mul, Complex.norm_conj, sq]
  have hrefl : Complex.Gamma z * Complex.Gamma (1 - z) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) :=
    Complex.Gamma_mul_Gamma_one_sub z
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = ((Real.cosh (Real.pi * y) : ℝ) : ℂ) := by
    have hmul : (Real.pi : ℂ) * z = (Real.pi : ℂ) / 2 + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      simp only [z, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hmul, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos (Real.pi * y)
  have hnorm_rhs : ‖Complex.Gamma z * Complex.Gamma (1 - z)‖ =
      Real.pi / Real.cosh (Real.pi * y) := by
    rw [hrefl, hsin, ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg]
    exact div_nonneg Real.pi_pos.le hcosh_pos.le
  have hexp_le_cosh : Real.exp (Real.pi * |y|) ≤ 2 * Real.cosh (Real.pi * y) := by
    rw [Real.cosh_eq]
    have h2 : 2 * ((Real.exp (Real.pi * y) + Real.exp (-(Real.pi * y))) / 2) =
        Real.exp (Real.pi * y) + Real.exp (-(Real.pi * y)) := by ring
    rw [h2]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      linarith [Real.exp_pos (-(Real.pi * y))]
    · rw [abs_of_nonpos hy, mul_neg]
      linarith [Real.exp_pos (Real.pi * y)]
  have hsq_le : ‖Complex.Gamma z‖ ^ 2 ≤ (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 := by
    have h1 : ‖Complex.Gamma z‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
      rw [← hnorm_sq, hnorm_rhs]
    have h2 : Real.pi / Real.cosh (Real.pi * y) ≤ 2 * Real.pi * Real.exp (-Real.pi * |y|) := by
      rw [div_le_iff₀ hcosh_pos]
      have hmul : 2 * Real.pi * Real.exp (-Real.pi * |y|) * Real.cosh (Real.pi * y) =
          Real.pi * (Real.exp (-Real.pi * |y|) * (2 * Real.cosh (Real.pi * y))) := by ring
      rw [hmul]
      calc Real.pi = Real.pi * 1 := (mul_one _).symm
        _ ≤ Real.pi * (Real.exp (-Real.pi * |y|) * (2 * Real.cosh (Real.pi * y))) := by
            refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
            calc (1 : ℝ) = Real.exp (-Real.pi * |y|) * Real.exp (Real.pi * |y|) := by
                  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
              _ ≤ Real.exp (-Real.pi * |y|) * (2 * Real.cosh (Real.pi * y)) :=
                  mul_le_mul_of_nonneg_left hexp_le_cosh (Real.exp_pos _).le
    have h3 : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|)) ^ 2 =
        2 * Real.pi * Real.exp (-Real.pi * |y|) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      congr 2
      ring
    linarith
  have hnonneg : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi / 2) * |y|) := by positivity
  exact le_of_sq_le_sq hsq_le hnonneg

private lemma norm_gamma_nat_add_half_add_mul_I (m : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ y : ℝ,
      ‖Complex.Gamma (((m : ℝ) + 1 / 2 : ℝ) + y * Complex.I)‖ ≤
        C₀ * (1 + |y|) ^ m * Real.exp (-(Real.pi / 2) * |y|) := by
  induction m with
  | zero =>
    refine ⟨Real.sqrt (2 * Real.pi), Real.sqrt_nonneg _, fun y => ?_⟩
    simpa using norm_gamma_half_add_mul_I y
  | succ m ih =>
    obtain ⟨C₀, hC₀, hbound⟩ := ih
    refine ⟨((m : ℝ) + 1) * C₀, mul_nonneg (by positivity) hC₀, fun y => ?_⟩
    let w : ℂ := (((m : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := by
      intro h
      have hre : w.re = 0 := by rw [h]; simp
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep : (((((m + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) = w + 1 := by
      simp only [w, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hstep, Complex.Gamma_add_one w hw_ne, norm_mul]
    have hwnorm : ‖w‖ ≤ ((m : ℝ) + 1) * (1 + |y|) := by
      have h1 : ‖w‖ ≤ ‖(((m : ℝ) + 1 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      have h2 : ‖(((m : ℝ) + 1 / 2 : ℝ) : ℂ)‖ = (m : ℝ) + 1 / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h3 : ‖(y : ℂ) * Complex.I‖ = |y| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h2, h3] at h1
      have h4 : |y| ≤ ((m : ℝ) + 1) * |y| :=
        le_mul_of_one_le_left (abs_nonneg y) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    calc ‖w‖ * ‖Complex.Gamma w‖
        ≤ (((m : ℝ) + 1) * (1 + |y|)) * (C₀ * (1 + |y|) ^ m * Real.exp (-(Real.pi / 2) * |y|)) :=
          mul_le_mul hwnorm (hbound y) (norm_nonneg _) (by positivity)
      _ = ((m : ℝ) + 1) * C₀ * (1 + |y|) ^ (m + 1) * Real.exp (-(Real.pi / 2) * |y|) := by
          rw [pow_succ']
          ring

private lemma norm_betaIntegral_le (w : ℂ) (hw : 1 ≤ w.re) (v : ℝ) (hv : 1 / 2 ≤ v) :
    ‖Complex.betaIntegral w (v : ℂ)‖ ≤ 2 := by
  have hw0 : 0 < w.re := by linarith
  have hv0 : 0 < ((v : ℂ)).re := by simpa using by linarith
  have hint : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent hw0 hv0
  have hint_norm : IntervalIntegrable
      (fun x : ℝ => ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖) volume 0 1 :=
    hint.norm
  have hrpow_int : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    have h0 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := (-1 / 2 : ℝ)) (by norm_num)
    have h1 := h0.comp_sub_left 1
    simpa using h1.symm
  have hle_ae : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 1),
      ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖ ≤ (1 - x) ^ (-1 / 2 : ℝ) := by
    have hne1 : ∀ᵐ x : ℝ ∂volume.restrict (Ioc 0 1), x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hsing : volume ({(1 : ℝ)} : Set ℝ) = 0 := volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hsing] with x hx _
      exact hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with x hx hx1
    have hx0 : 0 < x := hx.1
    have hx1' : x < 1 := lt_of_le_of_ne hx.2 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1'
    have hnorm1 : ‖(x : ℂ) ^ (w - 1)‖ = x ^ (w.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re]
    have hnorm2 : ‖(1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖ = (1 - x) ^ (v - 1) := by
      have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos h1x, Complex.sub_re, Complex.ofReal_re,
        Complex.one_re]
    rw [norm_mul, hnorm1, hnorm2]
    have hle1 : x ^ (w.re - 1) ≤ 1 :=
      Real.rpow_le_one hx0.le hx1'.le (by linarith)
    have hle2 : (1 - x) ^ (v - 1) ≤ (1 - x) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1x (sub_le_self 1 hx0.le) (by linarith)
    calc x ^ (w.re - 1) * (1 - x) ^ (v - 1)
        ≤ 1 * (1 - x) ^ (-1 / 2 : ℝ) :=
          mul_le_mul hle1 hle2 (Real.rpow_nonneg h1x.le _) zero_le_one
      _ = (1 - x) ^ (-1 / 2 : ℝ) := one_mul _
  have heval : ∫ x : ℝ in (0 : ℝ)..1, (1 - x) ^ (-1 / 2 : ℝ) = 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-1 / 2 : ℝ)) 1,
      sub_zero, sub_self, integral_rpow (Or.inl (by norm_num))]
    norm_num
  calc ‖Complex.betaIntegral w (v : ℂ)‖
      ≤ ∫ x : ℝ in (0 : ℝ)..1, ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ x : ℝ in (0 : ℝ)..1, (1 - x) ^ (-1 / 2 : ℝ) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_norm)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hrpow_int)
          hle_ae
    _ = 2 := heval

private lemma norm_gamma_add_nat_le_of_im_ge_one (s : ℂ) (hs : 1 ≤ |s.im|) (k : ℕ) :
    ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s + k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsk_im : 1 ≤ |(s + k).im| := by simpa using hs
    have hsk_ne : s + k ≠ 0 := by
      intro h
      have him : (s + k).im = 0 := by rw [h]; simp
      rw [him, abs_zero] at hsk_im
      linarith
    have hnorm_ge : 1 ≤ ‖s + k‖ := hsk_im.trans (Complex.abs_im_le_norm (s + k))
    have hstep : s + ((k + 1 : ℕ) : ℂ) = (s + k) + 1 := by push_cast; ring
    rw [hstep, Complex.Gamma_add_one _ hsk_ne, norm_mul]
    exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) hnorm_ge)

private lemma gamma_vertical_bound (a b c₁ c₂ : ℝ) (hc₁ : a < c₁) (hc₂ : c₂ < b)
    (hle : c₁ ≤ c₂) (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) :
    ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧ ∀ s : ℂ, c₁ ≤ s.re → s.re ≤ c₂ →
      ‖Complex.Gamma s‖ ≤ M * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|) := by
  set k : ℕ := ⌈max (1 - c₁) 0⌉₊
  have hk : 1 ≤ c₁ + k := by
    have := Nat.le_ceil (max (1 - c₁) 0)
    linarith [le_max_left (1 - c₁) 0]
  set m : ℕ := ⌈max (c₂ + k) 0⌉₊ + 1
  have hm : c₂ + k ≤ (m : ℝ) := by
    have := Nat.le_ceil (max (c₂ + k) 0)
    have hle_m : max (c₂ + k) 0 ≤ (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    linarith [le_max_left (c₂ + k) 0]
  obtain ⟨C₀, hC₀, hC₀_bound⟩ := norm_gamma_nat_add_half_add_mul_I m
  have hinv_gamma_cont : ContinuousOn (fun v : ℝ => (Real.Gamma v)⁻¹) (Icc (1 / 2) ((m : ℝ) + 1 / 2)) := by
    intro v hv
    have hv_pos : 0 < v := by linarith [hv.1]
    have hne : ∀ n : ℕ, v ≠ -(n : ℝ) := fun n h => by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdiff : ContinuousAt Real.Gamma v := (Real.differentiableAt_Gamma hne).continuousAt
    exact (hdiff.inv₀ (Real.Gamma_pos_of_pos hv_pos).ne').continuousWithinAt
  have hcomp_Icc : IsCompact (Icc (1 / 2 : ℝ) ((m : ℝ) + 1 / 2)) := isCompact_Icc
  have hne_Icc : (Icc (1 / 2 : ℝ) ((m : ℝ) + 1 / 2)).Nonempty :=
    ⟨1 / 2, le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
  obtain ⟨v₀, _, hv₀_max⟩ := hcomp_Icc.exists_isMaxOn hne_Icc hinv_gamma_cont
  let C₁ : ℝ := max ((Real.Gamma v₀)⁻¹) 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₁_bound : ∀ v ∈ Icc (1 / 2 : ℝ) ((m : ℝ) + 1 / 2), (Real.Gamma v)⁻¹ ≤ C₁ :=
    fun v hv => (hv₀_max hv).trans (le_max_left _ _)
  let K : Set ℂ := Icc c₁ c₂ ×ℂ Icc (-1) 1
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(c₁ : ℂ), ⟨le_rfl, hle⟩, by norm_num⟩
  have hK_cont : ContinuousOn Complex.Gamma K := by
    intro z hz
    have hz_strip : z.re ∈ Ioo a b := ⟨lt_of_lt_of_le hc₁ hz.1.1, lt_of_le_of_lt hz.1.2 hc₂⟩
    have hne : ∀ n : ℕ, z ≠ -(n : ℂ) := fun n h => by
      have hre : z.re = -(n : ℝ) := by rw [h]; simp
      exact hpole n ⟨hre ▸ hz_strip.1, hre ▸ hz_strip.2⟩
    exact (Complex.continuousAt_Gamma z hne).continuousWithinAt
  obtain ⟨z₀, _, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hK_cont.norm
  let M₀ : ℝ := max ‖Complex.Gamma z₀‖ 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hM₀_bound : ∀ z ∈ K, ‖Complex.Gamma z‖ ≤ M₀ :=
    fun z hz => (hz₀_max hz).trans (le_max_left _ _)
  refine ⟨max (C₁ * 2 * C₀) (M₀ * Real.exp (Real.pi / 2)), m, by positivity, fun s hs1 hs2 => ?_⟩
  rcases le_total 1 |s.im| with him | him
  · let w : ℂ := s + k
    have hw_re : 1 ≤ w.re := by
      simp only [w, Complex.add_re, Complex.natCast_re]
      linarith
    have hw_re_upper : w.re ≤ c₂ + k := by
      simp only [w, Complex.add_re, Complex.natCast_re]
      linarith
    set v : ℝ := (m : ℝ) + 1 / 2 - w.re
    have hv_mem : v ∈ Icc (1 / 2 : ℝ) ((m : ℝ) + 1 / 2) :=
      ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
    have hv_pos : 0 < (v : ℂ).re := by simp only [Complex.ofReal_re]; linarith [hv_mem.1]
    have hw_pos : 0 < w.re := by linarith
    have hwv : w + (v : ℂ) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [w, v]
      · simp [w]
    have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hw_pos hv_pos
    rw [hwv] at hbeta
    have hgv : Complex.Gamma (v : ℂ) = (Real.Gamma v : ℂ) := Complex.Gamma_ofReal v
    have hgv_pos : 0 < Real.Gamma v := Real.Gamma_pos_of_pos (by linarith [hv_mem.1])
    have hnorm_gv : ‖Complex.Gamma (v : ℂ)‖ = Real.Gamma v := by
      rw [hgv, Complex.norm_real, Real.norm_of_nonneg hgv_pos.le]
    have hw_norm_eq : ‖Complex.Gamma w‖ =
        (Real.Gamma v)⁻¹ * ‖Complex.Gamma (((m : ℝ) + 1 / 2 : ℝ) + s.im * Complex.I) *
          Complex.betaIntegral w (v : ℂ)‖ := by
      rw [← hbeta, norm_mul, hnorm_gv]
      field_simp [hgv_pos.ne']
    have hgamma_im : ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma w‖ :=
      norm_gamma_add_nat_le_of_im_ge_one s him k
    have hw_bound : ‖Complex.Gamma w‖ ≤
        (C₁ * 2 * C₀) * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|) := by
      rw [hw_norm_eq, norm_mul]
      have hb1 : (Real.Gamma v)⁻¹ ≤ C₁ := hC₁_bound v hv_mem
      have hb2 : ‖Complex.betaIntegral w (v : ℂ)‖ ≤ 2 := norm_betaIntegral_le w hw_re v hv_mem.1
      have hb3 := hC₀_bound s.im
      calc (Real.Gamma v)⁻¹ * (‖Complex.Gamma (((m : ℝ) + 1 / 2 : ℝ) + s.im * Complex.I)‖ *
            ‖Complex.betaIntegral w (v : ℂ)‖)
          ≤ C₁ * ((C₀ * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|)) * 2) := by
            refine mul_le_mul hb1 (mul_le_mul hb3 hb2 (norm_nonneg _) (by positivity))
              (by positivity) hC₁
        _ = (C₁ * 2 * C₀) * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|) := by ring
    refine hgamma_im.trans (hw_bound.trans ?_)
    gcongr
    exact le_max_left _ _
  · have hsK : s ∈ K := ⟨⟨hs1, hs2⟩, abs_le.mp him⟩
    have hM : ‖Complex.Gamma s‖ ≤ M₀ := hM₀_bound s hsK
    have hexp_ge : 1 ≤ Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|) := by
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hpow_ge : 1 ≤ (1 + |s.im|) ^ m := one_le_pow₀ (by linarith [abs_nonneg s.im])
    calc ‖Complex.Gamma s‖
        ≤ M₀ := hM
      _ = M₀ * 1 * 1 := by ring
      _ ≤ M₀ * (1 + |s.im|) ^ m * (Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |s.im|)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge hM₀) hexp_ge zero_le_one (by positivity)
      _ = (M₀ * Real.exp (Real.pi / 2)) * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|) := by ring
      _ ≤ max (C₁ * 2 * C₀) (M₀ * Real.exp (Real.pi / 2)) * (1 + |s.im|) ^ m *
            Real.exp (-(Real.pi / 2) * |s.im|) := by
          gcongr
          exact le_max_right _ _

private lemma pow_one_add_mul_exp_neg_bdd (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-δ * t) ≤ B := by
  have htend : Tendsto (fun t : ℝ => (1 + t) ^ m * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) δ hδ).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have h2 : (fun t : ℝ => (1 + t) ^ m * Real.exp (-δ * t)) =ᶠ[atTop]
        fun t : ℝ => Real.exp δ * ((1 + t) ^ (m : ℝ) * Real.exp (-δ * (1 + t))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.rpow_natCast]
      have hexp : Real.exp δ * Real.exp (-δ * (1 + t)) = Real.exp (-δ * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 + t) ^ m * Real.exp (-δ * t)
          = (1 + t) ^ m * (Real.exp δ * Real.exp (-δ * (1 + t))) := by rw [hexp]
        _ = Real.exp δ * ((1 + t) ^ m * Real.exp (-δ * (1 + t))) := by ring
    refine Tendsto.congr' h2.symm ?_
    simpa using h1.const_mul (Real.exp δ)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R, hR⟩ := htend 1 zero_lt_one
  let R' : ℝ := max R 0
  have hcont : ContinuousOn (fun t : ℝ => (1 + t) ^ m * Real.exp (-δ * t)) (Icc 0 R') := by
    fun_prop
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_right R 0⟩ hcont
  refine ⟨max ((1 + t₀) ^ m * Real.exp (-δ * t₀)) 1, by positivity, fun t ht => ?_⟩
  rcases le_total t R' with htR | htR
  · exact (ht₀ ⟨ht, htR⟩).trans (le_max_left _ _)
  · have hdist := hR t ((le_max_left R 0).trans htR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    exact hdist.le.trans (le_max_right _ _)

private lemma product_vertical_bound (a b α C c₁ c₂ : ℝ) (hc₁ : a < c₁) (hc₂ : c₂ < b)
    (hle : c₁ ≤ c₂) (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b))
    (hα : α < Real.pi / 2) (φ : ℂ → ℂ)
    (hφ_bound : ∀ s ∈ OMA.S_mo_153104.verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|)) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ s : ℂ, c₁ ≤ s.re → s.re ≤ c₂ →
      ‖Complex.Gamma s * φ s‖ ≤ M * Real.exp (-δ * |s.im|) := by
  obtain ⟨M₁, m, hM₁, hG⟩ := gamma_vertical_bound a b c₁ c₂ hc₁ hc₂ hle hpole
  set δ : ℝ := (Real.pi / 2 - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨B, hB, hB_bound⟩ := pow_one_add_mul_exp_neg_bdd m hδ
  let C' : ℝ := max C 0
  refine ⟨M₁ * C' * B, δ, by positivity, hδ, fun s hs1 hs2 => ?_⟩
  have hs_strip : s ∈ OMA.S_mo_153104.verticalStrip a b := ⟨by linarith, by linarith⟩
  have hφs : ‖φ s‖ ≤ C' * Real.exp (α * |s.im|) :=
    (hφ_bound s hs_strip).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hGs := hG s hs1 hs2
  have hB' := hB_bound |s.im| (abs_nonneg s.im)
  have hexp_eq : Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (α * |s.im|) =
      Real.exp (-δ * |s.im|) * Real.exp (-δ * |s.im|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [δ]
    ring
  calc ‖Complex.Gamma s * φ s‖
      = ‖Complex.Gamma s‖ * ‖φ s‖ := norm_mul _ _
    _ ≤ (M₁ * (1 + |s.im|) ^ m * Real.exp (-(Real.pi / 2) * |s.im|)) *
          (C' * Real.exp (α * |s.im|)) :=
        mul_le_mul hGs hφs (norm_nonneg _) (by positivity)
    _ = M₁ * C' * ((1 + |s.im|) ^ m * (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (α * |s.im|))) := by
        ring
    _ = M₁ * C' * (((1 + |s.im|) ^ m * Real.exp (-δ * |s.im|)) * Real.exp (-δ * |s.im|)) := by
        rw [hexp_eq]; ring_nf
    _ ≤ M₁ * C' * (B * Real.exp (-δ * |s.im|)) := by
        gcongr
    _ = M₁ * C' * B * Real.exp (-δ * |s.im|) := by ring

private lemma integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : ℝ => Real.exp (-δ * |y|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hδ 0).congr_fun (fun y hy => ?_) measurableSet_Iic
    have hy' : y ≤ 0 := hy
    dsimp only
    rw [abs_of_nonpos hy', mul_neg, neg_mul, neg_neg]
  · refine (integrableOn_exp_mul_Ioi (by linarith : -δ < 0) 0).congr_fun
      (fun y hy => ?_) measurableSet_Ioi
    have hy' : 0 < y := hy
    rw [abs_of_nonneg hy'.le]

private lemma mellinInv_integrand_continuous (a b c : ℝ) (hc₁ : a < c) (hc₂ : c < b)
    (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) (φ : ℂ → ℂ)
    (hφ_diff : DifferentiableOn ℂ φ (OMA.S_mo_153104.verticalStrip a b))
    {x : ℝ} (hx : 0 < x) :
    Continuous (fun y : ℝ =>
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))) := by
  have hline : Continuous (fun y : ℝ => ((c : ℂ) + (y : ℂ) * Complex.I)) := by fun_prop
  have hcpow : Continuous (fun y : ℝ => (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    exact (ContinuousAt.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).comp
      (hline.continuousAt (x := y))
  have hgamma : Continuous (fun y : ℝ => Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hne : ∀ n : ℕ, (c : ℂ) + (y : ℂ) * Complex.I ≠ -(n : ℂ) := fun n h => by
      have hre : c = -(n : ℝ) := by
        have := congr_arg Complex.re h
        simpa using this
      exact hpole n ⟨hre ▸ hc₁, hre ▸ hc₂⟩
    exact ContinuousAt.comp (g := Complex.Gamma) (Complex.continuousAt_Gamma _ hne) hline.continuousAt
  have hstrip_open : IsOpen (OMA.S_mo_153104.verticalStrip a b) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hphi : Continuous (fun y : ℝ => φ ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hy_mem : (c : ℂ) + (y : ℂ) * Complex.I ∈ OMA.S_mo_153104.verticalStrip a b := by
      simp [OMA.S_mo_153104.verticalStrip, hc₁, hc₂]
    exact ContinuousAt.comp (g := φ)
      (hφ_diff.continuousOn.continuousAt (hstrip_open.mem_nhds hy_mem)) hline.continuousAt
  exact hcpow.mul (hgamma.mul hphi)

private lemma mellinInv_eq_of_le (a b α C c₁ c₂ : ℝ) (hc₁ : a < c₁) (hc₂ : c₂ < b) (hle : c₁ ≤ c₂)
    (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) (hα : α < Real.pi / 2) (φ : ℂ → ℂ)
    (hφ_diff : DifferentiableOn ℂ φ (OMA.S_mo_153104.verticalStrip a b))
    (hφ_bound : ∀ s ∈ OMA.S_mo_153104.verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|))
    {x : ℝ} (hx : 0 < x) :
    mellinInv c₁ (fun s => Complex.Gamma s * φ s) x =
      mellinInv c₂ (fun s => Complex.Gamma s * φ s) x := by
  let F : ℂ → ℂ := fun s => (x : ℂ) ^ (-s) * (Complex.Gamma s * φ s)
  have hF_diff : DifferentiableOn ℂ F (OMA.S_mo_153104.verticalStrip a b) := by
    intro s hs
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (-z)) s :=
      (differentiableAt_id.neg).const_cpow (Or.inl hx_ne)
    have hs_ne : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h => by
      have hre : s.re = -(n : ℝ) := by rw [h]; simp
      exact hpole n ⟨hre ▸ hs.1, hre ▸ hs.2⟩
    have hd2 : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hs_ne
    have hd3 : DifferentiableWithinAt ℂ φ (OMA.S_mo_153104.verticalStrip a b) s := hφ_diff s hs
    exact (hd1.differentiableWithinAt.mul (hd2.differentiableWithinAt.mul hd3))
  obtain ⟨M, δ, hM, hδ, hGφ⟩ :=
    product_vertical_bound a b α C c₁ c₂ hc₁ hc₂ hle hpole hα φ hφ_bound
  let Cx : ℝ := max (x ^ (-c₁)) (x ^ (-c₂))
  have hCx : 0 ≤ Cx := le_max_of_le_left (Real.rpow_nonneg hx.le _)
  have hF_bound : ∀ u y : ℝ, c₁ ≤ u → u ≤ c₂ →
      ‖F ((u : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Cx * M * Real.exp (-δ * |y|) := by
    intro u y hu1 hu2
    have hre : ((u : ℂ) + (y : ℂ) * Complex.I).re = u := by simp
    have him : ((u : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hcpow_norm : ‖(x : ℂ) ^ (-((u : ℂ) + (y : ℂ) * Complex.I))‖ = x ^ (-u) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re, hre]
    have hx_le : x ^ (-u) ≤ Cx := by
      rcases le_total 1 x with hx1 | hx1
      · have : x ^ (-u) ≤ x ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        exact this.trans (le_max_left _ _)
      · have : x ^ (-u) ≤ x ^ (-c₂) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
        exact this.trans (le_max_right _ _)
    rw [show F ((u : ℂ) + (y : ℂ) * Complex.I) =
      (x : ℂ) ^ (-((u : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.Gamma ((u : ℂ) + (y : ℂ) * Complex.I) * φ ((u : ℂ) + (y : ℂ) * Complex.I)) from rfl,
      norm_mul, hcpow_norm]
    have h2 := hGφ ((u : ℂ) + (y : ℂ) * Complex.I) (by linarith) (by linarith)
    rw [him] at h2
    calc x ^ (-u) * ‖Complex.Gamma ((u : ℂ) + (y : ℂ) * Complex.I) *
            φ ((u : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ Cx * (M * Real.exp (-δ * |y|)) :=
          mul_le_mul hx_le h2 (norm_nonneg _) hCx
      _ = Cx * M * Real.exp (-δ * |y|) := by ring
  have hint_vert : ∀ c : ℝ, a < c → c < b → c₁ ≤ c → c ≤ c₂ →
      Integrable (fun y : ℝ => F ((c : ℂ) + (y : ℂ) * Complex.I)) volume := by
    intro c hc_a hc_b hc_1 hc_2
    refine (integrable_exp_neg_mul_abs hδ).const_mul (Cx * M) |>.mono' ?_ ?_
    · exact (mellinInv_integrand_continuous a b c hc_a hc_b hpole φ hφ_diff hx).aestronglyMeasurable
    · exact ae_of_all _ fun y => hF_bound c y hc_1 hc_2
  have hc₁_b : c₁ < b := hle.trans_lt hc₂
  have hc₂_a : a < c₂ := hc₁.trans_le hle
  have hint1 : Integrable (fun y : ℝ => F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    hint_vert c₁ hc₁ hc₁_b le_rfl hle
  have hint2 : Integrable (fun y : ℝ => F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    hint_vert c₂ hc₂_a hc₂ hle le_rfl
  have htend1 : Tendsto (fun R : ℝ => ∫ y : ℝ in -R..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have htend2 : Tendsto (fun R : ℝ => ∫ y : ℝ in -R..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hhoriz_tend : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ => ∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle_R : ∀ R : ℝ, 0 ≤ R →
        ‖∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ ≤
          (c₂ - c₁) * (Cx * M) * Real.exp (-δ * R) := by
      intro R hR
      have habs : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR]
      calc ‖∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ u : ℝ in c₁..c₂, ‖F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ u : ℝ in c₁..c₂, Cx * M * Real.exp (-δ * R) := by
            rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu => ?_
            · have hcont : ContinuousOn (fun u : ℝ => F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))
                  (Icc c₁ c₂) := by
                have hrect : ∀ u ∈ Icc c₁ c₂,
                    ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) ∈ OMA.S_mo_153104.verticalStrip a b :=
                  fun u hu => ⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩
                exact (hF_diff.continuousOn.comp (by fun_prop) hrect)
              exact (hcont.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
            · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
            · calc ‖F ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)‖
                  ≤ Cx * M * Real.exp (-δ * |sgn * R|) :=
                    hF_bound u (sgn * R) hu.1.le hu.2
                _ = Cx * M * Real.exp (-δ * R) := by rw [habs]
        _ = (c₂ - c₁) * (Cx * M) * Real.exp (-δ * R) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hzero : Tendsto (fun R : ℝ => (c₂ - c₁) * (Cx * M) * Real.exp (-δ * R)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ => Real.exp (-δ * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using hexp.const_mul ((c₂ - c₁) * (Cx * M))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact hle_R R hR
  have hcauchy : ∀ R : ℝ, 0 ≤ R →
      (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((-1 * R : ℝ) : ℂ) * Complex.I)) -
        (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((1 * R : ℝ) : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in -R..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in -R..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro R hR
    let z : ℂ := (c₁ : ℂ) + (-R : ℝ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (R : ℝ) * Complex.I
    have hsub : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ OMA.S_mo_153104.verticalStrip a b := by
      intro s hs
      have hre_mem : s.re ∈ Icc c₁ c₂ := by
        have hzre : z.re = c₁ := by simp [z]
        have hwre : w.re = c₂ := by simp [w]
        simpa [hzre, hwre, uIcc_of_le hle] using hs.1
      exact ⟨by linarith [hre_mem.1], by linarith [hre_mem.2]⟩
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hF_diff.mono hsub)
    simpa [z, w, neg_one_mul, one_mul] using hrect
  have hlim_zero :
      Tendsto (fun R : ℝ =>
        (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((-1 * R : ℝ) : ℂ) * Complex.I)) -
          (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((1 * R : ℝ) : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in -R..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in -R..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hcauchy R hR).symm
  have hlim_val :
      Tendsto (fun R : ℝ =>
        (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((-1 * R : ℝ) : ℂ) * Complex.I)) -
          (∫ u : ℝ in c₁..c₂, F ((u : ℂ) + ((1 * R : ℝ) : ℂ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in -R..R, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ in -R..R, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)))
        atTop
        (𝓝 (0 - 0 + Complex.I • (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)))) := by
    refine (((hhoriz_tend (-1) (by norm_num)).sub (hhoriz_tend 1 (by norm_num))).add
      (htend2.const_smul Complex.I)).sub (htend1.const_smul Complex.I)
  have heq : 0 - 0 + Complex.I • (∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 :=
    tendsto_nhds_unique hlim_val hlim_zero
  have heq_int : ∫ y : ℝ, F ((c₁ : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y : ℝ, F ((c₂ : ℂ) + (y : ℂ) * Complex.I) := by
    simp only [sub_zero, zero_add, smul_eq_mul, sub_eq_zero] at heq
    exact (mul_left_cancel₀ Complex.I_ne_zero heq).symm
  simp only [mellinInv, smul_eq_mul]
  congr 1

private lemma mellinInv_eq (a b α C c₁ c₂ : ℝ) (hc₁_a : a < c₁) (hc₁_b : c₁ < b)
    (hc₂_a : a < c₂) (hc₂_b : c₂ < b)
    (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) (hα : α < Real.pi / 2) (φ : ℂ → ℂ)
    (hφ_diff : DifferentiableOn ℂ φ (OMA.S_mo_153104.verticalStrip a b))
    (hφ_bound : ∀ s ∈ OMA.S_mo_153104.verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|))
    {x : ℝ} (hx : 0 < x) :
    mellinInv c₁ (fun s => Complex.Gamma s * φ s) x =
      mellinInv c₂ (fun s => Complex.Gamma s * φ s) x := by
  rcases le_total c₁ c₂ with hle | hle
  · exact mellinInv_eq_of_le a b α C c₁ c₂ hc₁_a hc₂_b hle hpole hα φ hφ_diff hφ_bound hx
  · exact (mellinInv_eq_of_le a b α C c₂ c₁ hc₂_a hc₁_b hle hpole hα φ hφ_diff hφ_bound hx).symm

private lemma mellinInv_norm_le (a b α C c : ℝ) (hc₁ : a < c) (hc₂ : c < b)
    (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) (hα : α < Real.pi / 2) (φ : ℂ → ℂ)
    (hφ_bound : ∀ s ∈ OMA.S_mo_153104.verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x →
      ‖mellinInv c (fun s => Complex.Gamma s * φ s) x‖ ≤ K * x ^ (-c) := by
  obtain ⟨M, δ, hM, hδ, hGφ⟩ :=
    product_vertical_bound a b α C c c hc₁ hc₂ le_rfl hpole hα φ hφ_bound
  let I : ℝ := ∫ y : ℝ, Real.exp (-δ * |y|)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun y => (Real.exp_pos _).le
  refine ⟨(2 * Real.pi)⁻¹ * (M * I), by positivity, fun x hx => ?_⟩
  rw [mellinInv, one_div, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_norm : ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      x ^ (-c) * (M * I) := by
    have hbd : ∀ y : ℝ,
        ‖(x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
          x ^ (-c) * M * Real.exp (-δ * |y|) := by
      intro y
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]
      have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
      have him : ((c : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hre]
      have h2 := hGφ ((c : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
      rw [him] at h2
      calc x ^ (-c) * ‖Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) *
              φ ((c : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ x ^ (-c) * (M * Real.exp (-δ * |y|)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx.le _)
        _ = x ^ (-c) * M * Real.exp (-δ * |y|) := by ring
    calc ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
            (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ∫ y : ℝ, ‖(x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
            (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, x ^ (-c) * M * Real.exp (-δ * |y|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ hbd)
          exact (integrable_exp_neg_mul_abs hδ).const_mul (x ^ (-c) * M)
      _ = x ^ (-c) * (M * I) := by
          rw [integral_const_mul]; ring
  calc (2 * Real.pi)⁻¹ *
        ‖∫ y : ℝ, (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) •
          (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (x ^ (-c) * (M * I)) :=
        mul_le_mul_of_nonneg_left (by simpa only [smul_eq_mul] using hint_norm) (by positivity)
    _ = (2 * Real.pi)⁻¹ * (M * I) * x ^ (-c) := by ring

private lemma mellinInv_continuousOn (a b α C c : ℝ) (hc₁ : a < c) (hc₂ : c < b)
    (hpole : ∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) (hα : α < Real.pi / 2) (φ : ℂ → ℂ)
    (hφ_diff : DifferentiableOn ℂ φ (OMA.S_mo_153104.verticalStrip a b))
    (hφ_bound : ∀ s ∈ OMA.S_mo_153104.verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|)) :
    ContinuousOn (fun x : ℝ => mellinInv c (fun s => Complex.Gamma s * φ s) x) (Ioi 0) := by
  obtain ⟨M, δ, hM, hδ, hGφ⟩ :=
    product_vertical_bound a b α C c c hc₁ hc₂ le_rfl hpole hα φ hφ_bound
  intro x₀ hx₀
  have hx₀_pos : 0 < x₀ := hx₀
  let F : ℝ → ℝ → ℂ := fun x y =>
    (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I))
  let Cx₀ : ℝ := max ((x₀ / 2) ^ (-c)) ((2 * x₀) ^ (-c))
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume := by
    filter_upwards [Ioi_mem_nhds hx₀_pos] with x hx
    exact (mellinInv_integrand_continuous a b c hc₁ hc₂ hpole φ hφ_diff hx).aestronglyMeasurable
  have hF_bound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ y : ℝ ∂volume, ‖F x y‖ ≤ Cx₀ * M * Real.exp (-δ * |y|) := by
    have hmem : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with x hx
    refine ae_of_all _ fun y => ?_
    have hx_pos : 0 < x := by linarith [hx.1]
    have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
    have him : ((c : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    have hcpow : ‖(x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))‖ = x ^ (-c) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, hre]
    have hx_le : x ^ (-c) ≤ Cx₀ := by
      rcases le_total 0 (-c) with hneg | hneg
      · have : x ^ (-c) ≤ (2 * x₀) ^ (-c) :=
          Real.rpow_le_rpow hx_pos.le hx.2.le hneg
        exact this.trans (le_max_right _ _)
      · have : x ^ (-c) ≤ (x₀ / 2) ^ (-c) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le hneg
        exact this.trans (le_max_left _ _)
    rw [show F x y = (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
      (Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) * φ ((c : ℂ) + (y : ℂ) * Complex.I)) from rfl,
      norm_mul, hcpow]
    have h2 := hGφ ((c : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    rw [him] at h2
    calc x ^ (-c) * ‖Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I) *
            φ ((c : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ Cx₀ * (M * Real.exp (-δ * |y|)) :=
          mul_le_mul hx_le h2 (norm_nonneg _) (by positivity)
      _ = Cx₀ * M * Real.exp (-δ * |y|) := by ring
  have hbound_int : Integrable (fun y : ℝ => Cx₀ * M * Real.exp (-δ * |y|)) volume :=
    (integrable_exp_neg_mul_abs hδ).const_mul (Cx₀ * M)
  have hF_cont : ∀ᵐ y : ℝ ∂volume, ContinuousAt (fun x : ℝ => F x y) x₀ := by
    refine ae_of_all _ fun y => ?_
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I))) x₀ :=
      Complex.continuousAt_ofReal_cpow_const x₀ _ (Or.inr hx₀_pos.ne')
    exact h1.mul_const _
  have hint_cont : ContinuousAt (fun x : ℝ => ∫ y : ℝ, F x y) x₀ :=
    continuousAt_of_dominated hF_meas hF_bound hbound_int hF_cont
  have hfull : ContinuousAt (fun x : ℝ => (1 / (2 * Real.pi)) • ∫ y : ℝ, F x y) x₀ :=
    hint_cont.const_smul (1 / (2 * Real.pi))
  simpa only [mellinInv, smul_eq_mul] using hfull.continuousWithinAt

end MO153104Proof

theorem OMA.solution : type_of% @OMA.S_mo_153104.main := by
  intro a b α C φ hab hpole hα hφ_diff hφ_bound c hc_a hc_b σ hσ_a hσ_b
  let f : ℝ → ℂ := fun x => mellinInv c (fun s => Complex.Gamma s * φ s) x
  let f_norm : ℝ → ℝ := fun x => ‖f x‖
  have hf_cont : ContinuousOn f_norm (Ioi 0) :=
    (MO153104Proof.mellinInv_continuousOn a b α C c hc_a hc_b hpole hα φ hφ_diff hφ_bound).norm
  have hf_loc : LocallyIntegrableOn f_norm (Ioi 0) :=
    hf_cont.locallyIntegrableOn measurableSet_Ioi
  let c₁ : ℝ := (a + σ) / 2
  let c₂ : ℝ := (σ + b) / 2
  have hc₁_a : a < c₁ := by simp only [c₁]; linarith
  have hc₁_σ : c₁ < σ := by simp only [c₁]; linarith
  have hc₁_b : c₁ < b := by linarith
  have hc₂_σ : σ < c₂ := by simp only [c₂]; linarith
  have hc₂_a : a < c₂ := by linarith
  have hc₂_b : c₂ < b := by simp only [c₂]; linarith
  obtain ⟨K₁, hK₁, hB₁⟩ :=
    MO153104Proof.mellinInv_norm_le a b α C c₁ hc₁_a hc₁_b hpole hα φ hφ_bound
  obtain ⟨K₂, hK₂, hB₂⟩ :=
    MO153104Proof.mellinInv_norm_le a b α C c₂ hc₂_a hc₂_b hpole hα φ hφ_bound
  have hf_top : f_norm =O[atTop] (· ^ (-c₂)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨K₂, eventually_gt_atTop (0 : ℝ) |>.mono fun x hx => ?_⟩
    have heq := MO153104Proof.mellinInv_eq a b α C c c₂ hc_a hc_b hc₂_a hc₂_b hpole hα φ
      hφ_diff hφ_bound hx
    have hnorm : f_norm x ≤ K₂ * x ^ (-c₂) := by
      simpa only [f_norm, f, heq] using hB₂ x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact hnorm
  have hf_bot : f_norm =O[𝓝[>] 0] (· ^ (-c₁)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨K₁, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
    have heq := MO153104Proof.mellinInv_eq a b α C c c₁ hc_a hc_b hc₁_a hc₁_b hpole hα φ
      hφ_diff hφ_bound hx
    have hnorm : f_norm x ≤ K₁ * x ^ (-c₁) := by
      simpa only [f_norm, f, heq] using hB₁ x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact hnorm
  have hmain := mellin_convergent_of_isBigO_scalar hf_loc hf_top hc₂_σ hf_bot hc₁_σ
  simpa only [f_norm, f, mul_comm] using hmain
