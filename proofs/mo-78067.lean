import OMAStatements.S_mo_78067

-- Problem: 
-- Upstream: formal-conjectures statements/mo-78067.lean:0 (declaration OMA.S_mo_78067.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)

open scoped ContDiff FourierTransform
open MeasureTheory Filter Topology

namespace OMA.S_mo_78067

lemma hasDerivAt_E (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (-2 * x * Real.exp (-x ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) _ x := ((hasDerivAt_pow 2 x).neg).exp
  convert h using 1
  simp only [Pi.neg_apply]
  push_cast
  ring

lemma hasDerivAt_E1 (x : ℝ) :
    HasDerivAt (fun x : ℝ => -2 * x * Real.exp (-x ^ 2))
      ((4 * x ^ 2 - 2) * Real.exp (-x ^ 2)) x := by
  have h : HasDerivAt (fun x : ℝ => -2 * x * Real.exp (-x ^ 2)) _ x :=
    ((hasDerivAt_id' x).const_mul (-2 : ℝ)).mul (hasDerivAt_E x)
  convert h using 1
  ring

lemma hasDerivAt_comp_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (fun x => f (c * x)) (c * deriv f (c * x)) x := by
  have h : HasDerivAt (fun x => f (c * x)) _ x :=
    (hf (c * x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul c)
  convert h using 1
  ring

lemma hasDerivAt_r {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (c x : ℝ) :
    HasDerivAt (fun x => φ (c * x) * Real.exp (-x ^ 2))
      (c * deriv φ (c * x) * Real.exp (-x ^ 2) + φ (c * x) * (-2 * x * Real.exp (-x ^ 2))) x := by
  exact (hasDerivAt_comp_mul hd c x).mul (hasDerivAt_E x)

lemma hasDerivAt_r1 {φ : ℝ → ℝ} (hd : Differentiable ℝ φ) (hd' : Differentiable ℝ (deriv φ))
    (c x : ℝ) :
    HasDerivAt (fun x => c * deriv φ (c * x) * Real.exp (-x ^ 2)
        + φ (c * x) * (-2 * x * Real.exp (-x ^ 2)))
      ((c * c * deriv (deriv φ) (c * x) + 2 * (c * deriv φ (c * x) * (-2 * x))
        + φ (c * x) * (4 * x ^ 2 - 2)) * Real.exp (-x ^ 2)) x := by
  have h : HasDerivAt (fun x => c * deriv φ (c * x) * Real.exp (-x ^ 2)
        + φ (c * x) * (-2 * x * Real.exp (-x ^ 2))) _ x :=
    (((hasDerivAt_comp_mul hd' c x).const_mul c).mul (hasDerivAt_E x)).add
    ((hasDerivAt_comp_mul hd c x).mul (hasDerivAt_E1 x))
  convert h using 1
  ring

lemma deriv_ofReal_comp {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) :
    deriv (fun x => ((f x : ℝ) : ℂ)) = fun x => ((f' x : ℝ) : ℂ) := by
  funext x
  exact (h x).ofReal_comp.deriv

lemma iteratedDeriv_two_tg {φ : ℝ → ℝ} (hd : Differentiable ℝ φ)
    (hd' : Differentiable ℝ (deriv φ)) (c : ℝ) :
    iteratedDeriv 2 (fun x => ((φ (c * x) * Real.exp (-x ^ 2) : ℝ) : ℂ)) =
      fun x => (((c * c * deriv (deriv φ) (c * x) + 2 * (c * deriv φ (c * x) * (-2 * x))
        + φ (c * x) * (4 * x ^ 2 - 2)) * Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  show iteratedDeriv (1 + 1) _ = _
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    deriv_ofReal_comp (hasDerivAt_r hd c), deriv_ofReal_comp (hasDerivAt_r1 hd hd' c)]

lemma norm_fourier_le (h : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 h ξ‖ ≤ ∫ x, ‖h x‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext x
  simp [Circle.norm_smul]

lemma hcs_iter {g : ℝ → ℂ} (hgc : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n g) := by
  induction n with
  | zero => simpa using hgc
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma cont_iter (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (n : ℕ) : Continuous (iteratedDeriv n g) :=
  hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)

lemma fourier_bound (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (ξ : ℝ) :
    ‖𝓕 g ξ‖ ≤ (∫ x, (‖g x‖ + ‖iteratedDeriv 2 g x‖)) * ‖(1 + ξ ^ 2)⁻¹‖ := by
  have hint : ∀ n : ℕ, Integrable (iteratedDeriv n g) := fun n =>
    (hg.continuous_iteratedDeriv n (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (hcs_iter hgc n)
  have hg0 : Integrable g := by simpa using hint 0
  have hF := congrFun (Real.fourier_iteratedDeriv (N := ⊤) (n := 2) hg (fun n _ => hint n)
    le_top) ξ
  have h1 := norm_fourier_le g ξ
  have h2 := norm_fourier_le (iteratedDeriv 2 g) ξ
  rw [hF, norm_smul] at h2
  have hn : ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ 2‖ = 4 * Real.pi ^ 2 * ξ ^ 2 := by
    rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [mul_one, mul_pow, mul_pow, sq_abs]
    norm_num
  rw [hn] at h2
  rw [integral_add hg0.norm (hint 2).norm]
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_mul_inv, le_div_iff₀ hpos]
  have hπ : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hN := norm_nonneg (𝓕 g ξ)
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hπ) (sq_nonneg ξ)) hN]

lemma eLpNorm_fourier_le (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    eLpNorm (𝓕 g) 1 volume ≤ ENNReal.ofReal (∫ x, (‖g x‖ + ‖iteratedDeriv 2 g x‖)) *
      ∫⁻ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ₑ := by
  rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (integral_nonneg fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal (fourier_bound g hg hgc ξ)

lemma bound_aux (a b d c x M : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hd : |d| ≤ M) :
    |a| + |c * c * d + 2 * (c * b * (-2 * x)) + a * (4 * x ^ 2 - 2)| ≤ 8 * M + 5 * M * x ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have e1 : |c * c * d| ≤ M := by
    calc |c * c * d| = c * c * |d| := by rw [abs_mul, abs_mul, abs_of_nonneg hc0]
      _ ≤ 1 * 1 * M := by gcongr
      _ = M := by ring
  have e2 : |2 * (c * b * (-2 * x))| ≤ 4 * M * |x| := by
    calc |2 * (c * b * (-2 * x))| = 4 * (c * |b| * |x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0, abs_neg]; norm_num; ring
      _ ≤ 4 * (1 * M * |x|) := by gcongr
      _ = 4 * M * |x| := by ring
  have e3 : |a * (4 * x ^ 2 - 2)| ≤ M * (4 * x ^ 2 + 2) := by
    rw [abs_mul]
    have : |4 * x ^ 2 - 2| ≤ 4 * x ^ 2 + 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
    exact mul_le_mul ha this (abs_nonneg _) hM
  have e4 : 4 * M * |x| ≤ M * (4 + x ^ 2) := by
    nlinarith [mul_nonneg hM (sq_nonneg (|x| - 2)), sq_abs x]
  have t1 := abs_add_le (c * c * d + 2 * (c * b * (-2 * x))) (a * (4 * x ^ 2 - 2))
  have t2 := abs_add_le (c * c * d) (2 * (c * b * (-2 * x)))
  nlinarith

theorem main_aux : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ {x : ℝ | 1 / 2 < |x| ∧ |x| ≤ 2} → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
    Tendsto (fun k : ℕ => eLpNorm (𝓕 (truncGauss φ k)) 1 volume) atTop (𝓝 0) := by
  intro φ hφ hcs hsupp _
  have hd : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hφ1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have hd' : Differentiable ℝ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ1).1
  have hφ2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ1).2
  obtain ⟨M0, hM0⟩ := hφ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨M1, hM1⟩ := hφ1.continuous.bounded_above_of_compact_support hcs.deriv
  obtain ⟨M2, hM2⟩ := hφ2.continuous.bounded_above_of_compact_support hcs.deriv.deriv
  set M := max M0 (max M1 M2) with hMdef
  have hA : ∀ y, |φ y| ≤ M := fun y => (hM0 y).trans (le_max_left _ _)
  have hB : ∀ y, |deriv φ y| ≤ M := fun y =>
    (hM1 y).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hC : ∀ y, |deriv (deriv φ) y| ≤ M := fun y =>
    (hM2 y).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hvan : ∀ y, |y| < 1 / 2 → φ y = 0 ∧ deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
    intro y hy
    have hy' : y ∉ tsupport φ := fun h => by have := (hsupp h).1; linarith
    refine ⟨image_eq_zero_of_notMem_tsupport hy', ?_, ?_⟩
    · by_contra h
      exact hy' (support_deriv_subset h)
    · by_contra h
      exact hy' (tsupport_deriv_subset (support_deriv_subset h))
  set c : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(k : ℤ)) with hcdef
  have hceq : ∀ k, c k = ((2 : ℝ) ^ k)⁻¹ := fun k => by
    simp only [hcdef, zpow_neg, zpow_natCast]
  have hc0 : ∀ k, 0 < c k := fun k => by rw [hceq]; positivity
  have hc1 : ∀ k, c k ≤ 1 := fun k => by
    rw [hceq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hct : Tendsto c atTop (𝓝 0) := by
    have : c = fun k : ℕ => ((2 : ℝ) ^ k)⁻¹ := funext hceq
    rw [this]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have htg : ∀ k, truncGauss φ k =
      fun x => ((φ (c k * x) * Real.exp (-x ^ 2) : ℝ) : ℂ) := fun k => rfl
  have hcd : ∀ k, ContDiff ℝ ∞ (truncGauss φ k) := by
    intro k
    rw [htg]
    have : ContDiff ℝ ∞ (fun x => φ (c k * x) * Real.exp (-x ^ 2)) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp this
  have hcsk : ∀ k, HasCompactSupport (truncGauss φ k) := by
    intro k
    rw [htg]
    have h1 := hcs.comp_smul (ne_of_gt (hc0 k))
    simp only [smul_eq_mul] at h1
    have h2 : HasCompactSupport (fun x => φ (c k * x) * Real.exp (-x ^ 2)) := h1.mul_right
    exact h2.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hform : ∀ k x, ‖truncGauss φ k x‖ + ‖iteratedDeriv 2 (truncGauss φ k) x‖ =
      (|φ (c k * x)| + |c k * c k * deriv (deriv φ) (c k * x)
        + 2 * (c k * deriv φ (c k * x) * (-2 * x)) + φ (c k * x) * (4 * x ^ 2 - 2)|)
        * Real.exp (-x ^ 2) := by
    intro k x
    rw [htg, iteratedDeriv_two_tg hd hd' (c k)]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    ring
  have hE : Integrable fun x : ℝ => Real.exp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hE2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2) := by
    simpa [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
  set D : ℝ → ℝ := fun x => 8 * M * Real.exp (-x ^ 2) + 5 * M * (x ^ 2 * Real.exp (-x ^ 2))
    with hDdef
  have hDint : Integrable D := (hE.const_mul _).add (hE2.const_mul _)
  have hS : Tendsto (fun k => ∫ x, (‖truncGauss φ k x‖ + ‖iteratedDeriv 2 (truncGauss φ k) x‖))
      atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k x => ‖truncGauss φ k x‖ + ‖iteratedDeriv 2 (truncGauss φ k) x‖)
      (f := fun _ => 0) D
      (fun k => ((hcd k).continuous.norm.add
        (cont_iter _ (hcd k) 2).norm).aestronglyMeasurable)
      hDint ?_ ?_
    · simpa using this
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (by positivity), hform]
      have hb := bound_aux (φ (c k * x)) (deriv φ (c k * x)) (deriv (deriv φ) (c k * x)) (c k) x M
        (hc0 k).le (hc1 k) (hA _) (hB _) (hC _)
      have he := Real.exp_pos (-x ^ 2)
      calc _ ≤ (8 * M + 5 * M * x ^ 2) * Real.exp (-x ^ 2) :=
            mul_le_mul_of_nonneg_right hb he.le
        _ = D x := by rw [hDdef]; ring
    · refine Eventually.of_forall fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      have h := hct.mul_const x
      rw [zero_mul] at h
      filter_upwards [(Metric.tendsto_nhds.mp h) (1 / 2) (by norm_num)] with k hk
      rw [Real.dist_eq, sub_zero] at hk
      obtain ⟨h1, h2, h3⟩ := hvan _ hk
      show (0 : ℝ) = ‖truncGauss φ k x‖ + ‖iteratedDeriv 2 (truncGauss φ k) x‖
      rw [hform, h1, h2, h3]
      simp
  have hK : ∫⁻ x : ℝ, ‖(1 + x ^ 2)⁻¹‖ₑ ≠ ⊤ :=
    ne_of_lt integrable_inv_one_add_sq.hasFiniteIntegral
  have hup := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hS) (Or.inr hK)
  rw [ENNReal.ofReal_zero, zero_mul] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => zero_le)
    (fun k => eLpNorm_fourier_le _ (hcd k) (hcsk k))


end OMA.S_mo_78067

theorem OMA.solution : type_of% @OMA.S_mo_78067.main := @OMA.S_mo_78067.main_aux
