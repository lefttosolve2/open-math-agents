import OMAStatements.S_mo_413854
import Mathlib

open scoped ContDiff
open Set Filter Topology MeasureTheory

namespace OMA.MO413854

open scoped ContDiff
open Set Filter Topology MeasureTheory

noncomputable def d1 : ℝ → ℝ := deriv Real.smoothTransition
noncomputable def d2 : ℝ → ℝ := deriv d1

lemma sT_smooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

lemma d1_smooth : ContDiff ℝ ∞ d1 := (contDiff_infty_iff_deriv.mp sT_smooth).2

lemma sT_diff : Differentiable ℝ Real.smoothTransition := (contDiff_infty_iff_deriv.mp sT_smooth).1

lemma d1_diff : Differentiable ℝ d1 := (contDiff_infty_iff_deriv.mp d1_smooth).1

lemma d2_cont : Continuous d2 := (contDiff_infty_iff_deriv.mp d1_smooth).2.continuous

lemma d1_cont : Continuous d1 := d1_smooth.continuous

lemma hasDerivAt_sT (x : ℝ) : HasDerivAt Real.smoothTransition (d1 x) x := (sT_diff x).hasDerivAt

lemma hasDerivAt_d1 (x : ℝ) : HasDerivAt d1 (d2 x) x := (d1_diff x).hasDerivAt

lemma d1_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : d1 x = 0 := by
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    simp [d1, this.deriv_eq]
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    simp [d1, this.deriv_eq]

lemma d2_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : d2 x = 0 := by
  have : d1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      exact d1_eq_zero (Or.inl hy)
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact d1_eq_zero (Or.inr hy)
  simp [d2, this.deriv_eq]

lemma d1_bound : ∃ C, ∀ x, |d1 x| ≤ C := by
  have hcs : HasCompactSupport d1 := by
    apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    exact d1_eq_zero hx
  obtain ⟨C, hC⟩ := d1_cont.bounded_above_of_compact_support hcs
  exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩

noncomputable def L (N x : ℝ) : ℝ := (Real.log x + 2 * N) / N
noncomputable def phi0 (N x : ℝ) : ℝ := Real.smoothTransition (L N x)
noncomputable def phi1 (N x : ℝ) : ℝ := d1 (L N x) * (x⁻¹ / N)
noncomputable def phi2 (N x : ℝ) : ℝ :=
  d2 (L N x) * (x⁻¹ / N) * (x⁻¹ / N) + d1 (L N x) * (-(x ^ 2)⁻¹ / N)
noncomputable def p (s x : ℝ) : ℝ := x ^ s
noncomputable def p1 (s x : ℝ) : ℝ := s * x ^ (s - 1)
noncomputable def p2 (m s x : ℝ) : ℝ := m * x ^ s / x ^ 2
noncomputable def W (N s x : ℝ) : ℝ := (phi0 N x - 1) * p s x
noncomputable def W1 (N s x : ℝ) : ℝ := phi1 N x * p s x + (phi0 N x - 1) * p1 s x
noncomputable def W2 (m N s x : ℝ) : ℝ :=
  phi2 N x * p s x + 2 * (phi1 N x * p1 s x) + (phi0 N x - 1) * p2 m s x
noncomputable def F (N s x : ℝ) : ℝ := (phi0 N x - 1) * phi1 N x * (p s x) ^ 2
noncomputable def F1 (m N s x : ℝ) : ℝ :=
  phi1 N x * phi1 N x * (p s x) ^ 2 + (phi0 N x - 1) * phi2 N x * (p s x) ^ 2 +
    (phi0 N x - 1) * phi1 N x * (2 * p s x * p1 s x)

section
variable {m s N x : ℝ}

lemma hasDerivAt_L (hN : N ≠ 0) (hx : 0 < x) : HasDerivAt (L N) (x⁻¹ / N) x := by
  have := ((Real.hasDerivAt_log hx.ne').add_const (2 * N)).div_const N
  exact this

lemma hasDerivAt_phi0 (hN : N ≠ 0) (hx : 0 < x) : HasDerivAt (phi0 N) (phi1 N x) x :=
  (hasDerivAt_sT (L N x)).comp x (hasDerivAt_L hN hx)

lemma hasDerivAt_phi1 (hN : N ≠ 0) (hx : 0 < x) : HasDerivAt (phi1 N) (phi2 N x) x := by
  have h1 := (hasDerivAt_d1 (L N x)).comp x (hasDerivAt_L hN hx)
  have h2 : HasDerivAt (fun y : ℝ => y⁻¹ / N) (-(x ^ 2)⁻¹ / N) x :=
    (hasDerivAt_inv hx.ne').div_const N
  exact h1.mul h2

lemma hasDerivAt_p (s : ℝ) (hx : 0 < x) : HasDerivAt (p s) (p1 s x) x :=
  Real.hasDerivAt_rpow_const (Or.inl hx.ne')

lemma hasDerivAt_p1 (hs : s * (s - 1) = m) (hx : 0 < x) : HasDerivAt (p1 s) (p2 m s x) x := by
  have := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hx.ne')).const_mul s
  refine this.congr_deriv ?_
  simp only [p2]
  rw [show s - 1 - 1 = s - 2 by ring, Real.rpow_sub hx, Real.rpow_two, ← hs]
  ring

lemma hasDerivAt_W (hN : N ≠ 0) (hx : 0 < x) : HasDerivAt (W N s) (W1 N s x) x :=
  ((hasDerivAt_phi0 hN hx).sub_const 1).mul (hasDerivAt_p s hx)

lemma hasDerivAt_W1 (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    HasDerivAt (W1 N s) (W2 m N s x) x := by
  have h := ((hasDerivAt_phi1 hN hx).mul (hasDerivAt_p s hx)).add
    (((hasDerivAt_phi0 hN hx).sub_const 1).mul (hasDerivAt_p1 hs hx))
  refine h.congr_deriv ?_
  simp only [W2]
  ring

lemma deriv2_W (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    deriv (deriv (W N s)) x = W2 m N s x := by
  have heq : deriv (W N s) =ᶠ[𝓝 x] W1 N s := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_W hN hy).deriv
  rw [heq.deriv_eq]
  exact (hasDerivAt_W1 hs hN hx).deriv

lemma hasDerivAt_F (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    HasDerivAt (F N s) (F1 m N s x) x := by
  have h := (((hasDerivAt_phi0 hN hx).sub_const 1).mul (hasDerivAt_phi1 hN hx)).mul
    ((hasDerivAt_p s hx).pow 2)
  refine h.congr_deriv ?_
  simp only [F1]
  norm_num
  ring

lemma integrand_eq (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    W N s x * (-deriv (deriv (W N s)) x + m * W N s x / x ^ 2) =
      phi1 N x ^ 2 * p s x ^ 2 - F1 m N s x := by
  rw [deriv2_W hs hN hx]
  simp only [W, W2, F1, p2, p]
  ring

lemma L_neg (hN : 0 < N) (hx : 0 < x) (hxa : x < Real.exp (-2 * N)) : L N x < 0 := by
  have : Real.log x < -2 * N := (Real.log_lt_iff_lt_exp hx).mpr hxa
  simp only [L]
  apply div_neg_of_neg_of_pos _ hN
  linarith

lemma L_gt_one (hN : 0 < N) (hx : 0 < x) (hxb : Real.exp (-N) < x) : 1 < L N x := by
  have : -N < Real.log x := (Real.lt_log_iff_exp_lt hx).mpr hxb
  simp only [L]
  rw [lt_div_iff₀ hN]
  linarith

lemma phi_zero (hN : 0 < N) (hx : 0 < x) (h : x < Real.exp (-2 * N) ∨ Real.exp (-N) < x) :
    phi1 N x = 0 ∧ phi2 N x = 0 := by
  have hL : L N x < 0 ∨ 1 < L N x := by
    rcases h with h | h
    · exact Or.inl (L_neg hN hx h)
    · exact Or.inr (L_gt_one hN hx h)
  simp [phi1, phi2, d1_eq_zero hL, d2_eq_zero hL]

lemma cont_phi2 (hN : N ≠ 0) (hx : 0 < x) : ContinuousAt (phi2 N) x := by
  have hL : ContinuousAt (L N) x := (hasDerivAt_L hN hx).continuousAt
  have hi : ContinuousAt (fun y : ℝ => y⁻¹ / N) x := (continuousAt_inv₀ hx.ne').div_const N
  have hi2 : ContinuousAt (fun y : ℝ => -(y ^ 2)⁻¹ / N) x :=
    (((continuous_pow 2).continuousAt).inv₀ (pow_ne_zero 2 hx.ne')).neg.div_const N
  exact (((d2_cont.continuousAt.comp hL).mul hi).mul hi).add ((d1_cont.continuousAt.comp hL).mul hi2)

lemma cont_G (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    ContinuousAt (fun y => phi1 N y ^ 2 * p s y ^ 2 - F1 m N s y) x := by
  have h0 : ContinuousAt (phi0 N) x := (hasDerivAt_phi0 hN hx).continuousAt
  have h1 : ContinuousAt (phi1 N) x := (hasDerivAt_phi1 hN hx).continuousAt
  have h2 : ContinuousAt (phi2 N) x := cont_phi2 hN hx
  have h3 : ContinuousAt (p s) x := (hasDerivAt_p s hx).continuousAt
  have h4 : ContinuousAt (p1 s) x := (hasDerivAt_p1 hs hx).continuousAt
  simp only [F1]
  fun_prop

lemma cont_F1 (hs : s * (s - 1) = m) (hN : N ≠ 0) (hx : 0 < x) :
    ContinuousAt (F1 m N s) x := by
  have h0 : ContinuousAt (phi0 N) x := (hasDerivAt_phi0 hN hx).continuousAt
  have h1 : ContinuousAt (phi1 N) x := (hasDerivAt_phi1 hN hx).continuousAt
  have h2 : ContinuousAt (phi2 N) x := cont_phi2 hN hx
  have h3 : ContinuousAt (p s) x := (hasDerivAt_p s hx).continuousAt
  have h4 : ContinuousAt (p1 s) x := (hasDerivAt_p1 hs hx).continuousAt
  have : F1 m N s = fun y => phi1 N y * phi1 N y * (p s y) ^ 2 +
      (phi0 N y - 1) * phi2 N y * (p s y) ^ 2 + (phi0 N y - 1) * phi1 N y * (2 * p s y * p1 s y) :=
    rfl
  rw [this]
  fun_prop

end

lemma key {m s C N : ℝ} (hs : s * (s - 1) = m) (hs2 : 1 ≤ 2 * s) (hC : ∀ x, |d1 x| ≤ C)
    (hN1 : 1 ≤ N) :
    IntegrableOn (fun r => W N s r ^ 2) (Ioi 0) ∧
    IntegrableOn (fun r => W N s r * (-deriv (deriv (W N s)) r + m * W N s r / r ^ 2)) (Ioi 0) ∧
    0 ≤ (∫ r in Ioi 0, W N s r ^ 2) ∧ (∫ r in Ioi 0, W N s r ^ 2) ≤ 1 / N ∧
    0 ≤ (∫ r in Ioi 0, W N s r * (-deriv (deriv (W N s)) r + m * W N s r / r ^ 2)) ∧
    (∫ r in Ioi 0, W N s r * (-deriv (deriv (W N s)) r + m * W N s r / r ^ 2)) ≤
      4 * C ^ 2 / N := by
  have hN0 : 0 < N := by linarith
  have hN : N ≠ 0 := hN0.ne'
  have hs0 : 0 ≤ s := by linarith
  set a := Real.exp (-2 * N) with ha
  set b := Real.exp (-N) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have hb0 : 0 < b := Real.exp_pos _
  have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
  have he1 : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  have hb1 : 2 * b ≤ 1 := by
    have h1 : b ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-1)]
  have hbN : b ≤ 1 / N := by
    rw [hb, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hN0 (by linarith [Real.add_one_le_exp N])
  have hWz : ∀ x, b < x → W N s x = 0 := by
    intro x hx
    have hx0 : 0 < x := hb0.trans hx
    have : phi0 N x = 1 := Real.smoothTransition.one_of_one_le (L_gt_one hN0 hx0 hx).le
    simp [W, this]
  have hWb : ∀ x ∈ Ioc (0 : ℝ) b, ‖W N s x ^ 2‖ ≤ 1 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have h1 := Real.smoothTransition.nonneg (L N x)
    have h2 := Real.smoothTransition.le_one (L N x)
    have h3 : 0 ≤ x ^ s := Real.rpow_nonneg hx0.le s
    have h4 : x ^ s ≤ 1 := Real.rpow_le_one hx0.le hx1 hs0
    have h5 : 0 ≤ (1 - phi0 N x) * x ^ s := mul_nonneg (by simp only [phi0]; linarith) h3
    have h6 : (1 - phi0 N x) * x ^ s ≤ 1 := mul_le_one₀ (by simp only [phi0]; linarith) h3 h4
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : W N s x ^ 2 = ((1 - phi0 N x) * x ^ s) ^ 2 := by simp only [W, p]; ring
    rw [this]
    exact pow_le_one₀ h5 h6
  have hWc : ContinuousOn (fun x => W N s x ^ 2) (Ioc 0 b) :=
    fun x hx => ((hasDerivAt_W (s := s) hN hx.1).continuousAt.pow 2).continuousWithinAt
  have hW_int_b : IntegrableOn (fun x => W N s x ^ 2) (Ioc 0 b) := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const measure_Ioc_lt_top.ne)
      (hWc.aestronglyMeasurable measurableSet_Ioc) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc hWb
  have hout : ∀ x ∈ Ioi (0 : ℝ) \ Ioc 0 b, b < x := by
    intro x ⟨hx0, hx1⟩
    simp only [mem_Ioc, not_and_or, not_le] at hx1
    rcases hx1 with h | h
    · exact absurd (show (0 : ℝ) < x from hx0) h
    · exact h
  have hW_int : IntegrableOn (fun x => W N s x ^ 2) (Ioi 0) := by
    refine hW_int_b.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro x hx
    simp [hWz x (hout x hx)]
  have hW_eq : (∫ r in Ioi 0, W N s r ^ 2) = ∫ r in Ioc 0 b, W N s r ^ 2 := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    simp [hWz x (hout x hx)]
  have hW_le : (∫ r in Ioi 0, W N s r ^ 2) ≤ 1 / N := by
    rw [hW_eq]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hWb
    rw [Real.volume_real_Ioc_of_le hb0.le] at this
    have h2 := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
    linarith
  have hW_nn : 0 ≤ ∫ r in Ioi 0, W N s r ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi (fun x _ => sq_nonneg _)
  set I : ℝ → ℝ := fun r => W N s r * (-deriv (deriv (W N s)) r + m * W N s r / r ^ 2) with hI
  set G : ℝ → ℝ := fun y => phi1 N y ^ 2 * p s y ^ 2 - F1 m N s y with hG
  have hIG : ∀ x, 0 < x → I x = G x := fun x hx => integrand_eq hs hN hx
  have hIz : ∀ x, 0 < x → (x < a ∨ b < x) → I x = 0 := by
    intro x hx h
    obtain ⟨h1, h2⟩ := phi_zero hN0 hx h
    rw [hIG x hx]
    simp only [hG, F1, h1, h2]
    ring
  have hI1 : a / 2 ≤ 2 * b := by linarith
  have hsub : uIcc (a / 2) (2 * b) ⊆ Ioi 0 := by
    rw [uIcc_of_le hI1]
    intro x hx
    exact lt_of_lt_of_le (by positivity) hx.1
  have hGc : ContinuousOn G (uIcc (a / 2) (2 * b)) :=
    fun x hx => (cont_G hs hN (hsub hx)).continuousWithinAt
  have hF1c : ContinuousOn (F1 m N s) (uIcc (a / 2) (2 * b)) :=
    fun x hx => (cont_F1 hs hN (hsub hx)).continuousWithinAt
  have hQc : ContinuousOn (fun y => phi1 N y ^ 2 * p s y ^ 2) (uIcc (a / 2) (2 * b)) := by
    intro x hx
    have h1 : ContinuousAt (phi1 N) x := (hasDerivAt_phi1 hN (hsub hx)).continuousAt
    have h3 : ContinuousAt (p s) x := (hasDerivAt_p s (hsub hx)).continuousAt
    exact ((h1.pow 2).mul (h3.pow 2)).continuousWithinAt
  have hIcc : IntegrableOn I (Icc (a / 2) (2 * b)) := by
    have : ContinuousOn I (Icc (a / 2) (2 * b)) := by
      rw [← uIcc_of_le hI1]
      exact hGc.congr (fun x hx => hIG x (hsub hx))
    exact this.integrableOn_compact isCompact_Icc
  have hI_int : IntegrableOn I (Ioi 0) := by
    refine hIcc.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
    intro x ⟨hx0, hx1⟩
    apply hIz x hx0
    simp only [mem_Icc, not_and_or, not_le] at hx1
    rcases hx1 with h | h
    · left; linarith
    · right; linarith
  have hI_eq : (∫ r in Ioi 0, I r) = ∫ r in (a / 2)..(2 * b), I r := by
    rw [intervalIntegral.integral_of_le hI1]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · intro x hx
      exact lt_of_lt_of_le (by positivity) hx.1.le
    · intro x ⟨hx0, hx1⟩
      apply hIz x hx0
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx1
      rcases hx1 with h | h
      · left; linarith
      · right; linarith
  have hF0a : F N s (a / 2) = 0 := by
    have := (phi_zero hN0 (by positivity : (0 : ℝ) < a / 2) (Or.inl (by linarith))).1
    simp [F, this]
  have hF0b : F N s (2 * b) = 0 := by
    have := (phi_zero hN0 (by positivity : (0 : ℝ) < 2 * b) (Or.inr (by linarith))).1
    simp [F, this]
  have hJ : (∫ r in (a / 2)..(2 * b), I r) =
      ∫ r in (a / 2)..(2 * b), phi1 N r ^ 2 * p s r ^ 2 := by
    rw [intervalIntegral.integral_congr (fun x hx => hIG x (hsub hx))]
    simp only [hG]
    rw [intervalIntegral.integral_sub hQc.intervalIntegrable hF1c.intervalIntegrable,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_F hs hN (hsub hx))
        hF1c.intervalIntegrable, hF0a, hF0b]
    ring
  have hJ_nn : 0 ≤ ∫ r in (a / 2)..(2 * b), phi1 N r ^ 2 * p s r ^ 2 :=
    intervalIntegral.integral_nonneg hI1 (fun x _ => by positivity)
  have hinv_c : ContinuousOn (fun y : ℝ => C ^ 2 / N ^ 2 * y⁻¹) (uIcc (a / 2) (2 * b)) :=
    continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => (hsub hx).ne'))
  have hJ_le : (∫ r in (a / 2)..(2 * b), phi1 N r ^ 2 * p s r ^ 2) ≤
      ∫ r in (a / 2)..(2 * b), C ^ 2 / N ^ 2 * r⁻¹ := by
    apply intervalIntegral.integral_mono_on hI1 hQc.intervalIntegrable hinv_c.intervalIntegrable
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hx0' : x ≠ 0 := hx0.ne'
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hpx : p s x ^ 2 ≤ x := by
      simp only [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      calc x ^ (s * ((2 : ℕ) : ℝ)) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by push_cast; linarith)
        _ = x := Real.rpow_one x
    have hd : d1 (L N x) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC _) 2
    have e : C ^ 2 * ((x⁻¹ / N) ^ 2 * x) = C ^ 2 / N ^ 2 * x⁻¹ := by
      field_simp
    calc phi1 N x ^ 2 * p s x ^ 2 = d1 (L N x) ^ 2 * ((x⁻¹ / N) ^ 2 * p s x ^ 2) := by
          simp only [phi1]; ring
      _ ≤ C ^ 2 * ((x⁻¹ / N) ^ 2 * x) :=
          mul_le_mul hd (mul_le_mul_of_nonneg_left hpx (by positivity)) (by positivity)
            (by positivity)
      _ = C ^ 2 / N ^ 2 * x⁻¹ := e
  have hlog : (∫ r in (a / 2)..(2 * b), C ^ 2 / N ^ 2 * r⁻¹) =
      C ^ 2 / N ^ 2 * (Real.log 4 + N) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) (by positivity)]
    congr 1
    have : 2 * b / (a / 2) = 4 * Real.exp N := by
      rw [ha, hb]
      have h1 : Real.exp (-N) = Real.exp (-2 * N) * Real.exp N := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      field_simp
      ring
    rw [this, Real.log_mul (by norm_num) (Real.exp_pos N).ne', Real.log_exp]
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have hfin : C ^ 2 / N ^ 2 * (Real.log 4 + N) ≤ 4 * C ^ 2 / N := by
    calc C ^ 2 / N ^ 2 * (Real.log 4 + N) ≤ C ^ 2 / N ^ 2 * (4 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * C ^ 2 / N := by field_simp
  refine ⟨hW_int, hI_int, hW_nn, hW_le, ?_, ?_⟩
  · rw [hI_eq, hJ]; exact hJ_nn
  · rw [hI_eq, hJ]; linarith

end OMA.MO413854

theorem OMA.solution : type_of% @OMA.S_mo_413854.main := by
  intro m hm χ hχs hχr hχ1 hχR
  obtain ⟨R, hR⟩ := hχR
  obtain ⟨C, hC⟩ := OMA.MO413854.d1_bound
  set s := OMA.S_mo_413854.tplus m with hs_def
  have hD : 0 ≤ 1 + 4 * m := by linarith
  have hsq := Real.sq_sqrt hD
  have hs : s * (s - 1) = m := by
    simp only [hs_def, OMA.S_mo_413854.tplus]
    linear_combination (1 / 4 : ℝ) * hsq
  have hs2 : 1 ≤ 2 * s := by
    simp only [hs_def, OMA.S_mo_413854.tplus]
    linarith [Real.sqrt_nonneg (1 + 4 * m)]
  have hWp : ∀ (N x : ℝ), χ x * x ^ s - (1 - OMA.MO413854.phi0 N x) * x ^ s - χ x * x ^ s =
      OMA.MO413854.W N s x := by
    intro N x
    simp only [OMA.MO413854.W, OMA.MO413854.p]
    ring
  have hN1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := n.cast_nonneg (α := ℝ)
    linarith
  refine ⟨fun n x => χ x * x ^ s - (1 - OMA.MO413854.phi0 ((n : ℝ) + 1) x) * x ^ s, ?_, ?_, ?_⟩
  · intro n
    have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [hN1 n]
    have ha1 : Real.exp (-2 * ((n : ℝ) + 1)) ≤ 1 :=
      (Real.exp_le_exp.mpr (by linarith : -2 * ((n : ℝ) + 1) ≤ 0)).trans_eq Real.exp_zero
    simp only [OMA.S_mo_413854.IsTestFn]
    refine ⟨?_, Real.exp (-2 * ((n : ℝ) + 1)), max R 1 + 1, Real.exp_pos _, ?_, ?_⟩
    · intro x hx
      have hx' : 0 < x := hx
      apply ContDiffAt.contDiffWithinAt
      have h1 : ContDiffAt ℝ ∞ χ x := hχs.contDiffAt (Ioi_mem_nhds hx')
      have h2 : ContDiffAt ℝ ∞ (fun y : ℝ => y ^ s) x := Real.contDiffAt_rpow_const_of_ne hx'.ne'
      have hL : ContDiffAt ℝ ∞ (OMA.MO413854.L ((n : ℝ) + 1)) x :=
        ((Real.contDiffAt_log.mpr hx'.ne').add contDiffAt_const).div_const _
      have h3 : ContDiffAt ℝ ∞ (OMA.MO413854.phi0 ((n : ℝ) + 1)) x :=
        Real.smoothTransition.contDiff.contDiffAt.comp x hL
      exact (h1.mul h2).sub ((contDiffAt_const.sub h3).mul h2)
    · linarith [le_max_right R 1]
    · intro r hr hr'
      rcases hr' with h | h
      · have hL := OMA.MO413854.L_neg hN0 hr h
        have h0 : OMA.MO413854.phi0 ((n : ℝ) + 1) r = 0 :=
          Real.smoothTransition.zero_of_nonpos hL.le
        have hχ' : χ r = 1 := hχ1 r ⟨hr, by linarith⟩
        simp [h0, hχ']
      · have hχ0 : χ r = 0 := hR r (by linarith [le_max_left R 1])
        have hb : Real.exp (-((n : ℝ) + 1)) < r := by
          have : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
            (Real.exp_le_exp.mpr (by linarith : -((n : ℝ) + 1) ≤ 0)).trans_eq Real.exp_zero
          linarith [le_max_right R 1]
        have h1 : OMA.MO413854.phi0 ((n : ℝ) + 1) r = 1 :=
          Real.smoothTransition.one_of_one_le (OMA.MO413854.L_gt_one hN0 hr hb).le
        simp [h1, hχ0]
  · intro n
    have K := OMA.MO413854.key (m := m) hs hs2 hC (hN1 n)
    simp only [OMA.S_mo_413854.opA, hWp]
    exact ⟨K.1, K.2.1⟩
  · simp only [OMA.S_mo_413854.opA, hWp]
    have hup : Tendsto (fun n : ℕ => (1 + 4 * C ^ 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 + 4 * C ^ 2)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
    · intro n
      have K := OMA.MO413854.key (m := m) hs hs2 hC (hN1 n)
      exact add_nonneg K.2.2.1 K.2.2.2.2.1
    · intro n
      have K := OMA.MO413854.key (m := m) hs hs2 hC (hN1 n)
      have h1 := K.2.2.2.1
      have h2 := K.2.2.2.2.2
      calc _ ≤ 1 / ((n : ℝ) + 1) + 4 * C ^ 2 / ((n : ℝ) + 1) := add_le_add h1 h2
        _ = (1 + 4 * C ^ 2) * (1 / ((n : ℝ) + 1)) := by ring
