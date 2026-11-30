import OMAStatements.S_mo_383425

namespace OMA.P_mo_383425

open MeasureTheory Filter Topology OMA.S_mo_383425
open scoped Real

private lemma norm_sq_E1 (z : E 1) : ‖z‖ ^ 2 = (z 0).re ^ 2 + (z 0).im ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_one, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma norm_E1 (z : E 1) : ‖z‖ = ‖z 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private def Omega : Set (E 1) := {z | ‖z‖ < 1}

private noncomputable def rho (z : E 1) : ℝ := ‖z‖ ^ 2 - 1

private lemma rho_eq (z : E 1) : rho z = (z 0).re ^ 2 + (z 0).im ^ 2 - 1 := by
  rw [rho, norm_sq_E1]

private lemma proj_rs_apply (x : E 1) :
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ) x = x 0 := rfl

private lemma rho_hasFDerivAt (z : E 1) :
    HasFDerivAt rho
      ((2 * (z 0).re) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) +
       (2 * (z 0).im) • (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ))) z := by
  have hre : HasFDerivAt (fun w : E 1 => (w 0).re)
      (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).hasFDerivAt
  have him : HasFDerivAt (fun w : E 1 => (w 0).im)
      (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) z :=
    Complex.imCLM.hasFDerivAt.comp z ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).hasFDerivAt
  have htot := ((hre.pow 2).add (him.pow 2)).sub (hasFDerivAt_const (1 : ℝ) z)
  have htot' : HasFDerivAt rho
      (((2 : ℕ) • ((z 0).re ^ (2 - 1))) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) +
       ((2 : ℕ) • ((z 0).im ^ (2 - 1))) • (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) - 0) z :=
    htot.congr_of_eventuallyEq (Eventually.of_forall fun w => rho_eq w)
  have hL :
      ((2 : ℕ) • ((z 0).re ^ (2 - 1))) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) +
      ((2 : ℕ) • ((z 0).im ^ (2 - 1))) • (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) - 0 =
      (2 * (z 0).re) • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) +
      (2 * (z 0).im) • (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ)) := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      proj_rs_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply]
    ring
  rwa [hL] at htot'

private lemma omega_strictlyPseudoconvex : IsStrictlyPseudoconvexDomain Omega := by
  have hball : Omega = Metric.ball (0 : E 1) 1 := by
    ext z; simp [Omega, Metric.mem_ball, dist_zero_right]
  have hopen : IsOpen Omega := by rw [hball]; exact Metric.isOpen_ball
  have hconn : IsConnected Omega := by
    rw [hball]
    exact (convex_ball (0 : E 1) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  have hbdd : Bornology.IsBounded Omega := by rw [hball]; exact Metric.isBounded_ball
  have hcd : ContDiff ℝ 2 rho := by
    have hfun : rho = fun w : E 1 => (w 0).re ^ 2 + (w 0).im ^ 2 - 1 := funext rho_eq
    rw [hfun]
    have hre : ContDiff ℝ 2 (fun w : E 1 => (w 0).re) :=
      Complex.reCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff
    have him : ContDiff ℝ 2 (fun w : E 1 => (w 0).im) :=
      Complex.imCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).restrictScalars ℝ).contDiff
    exact ((hre.pow 2).add (him.pow 2)).sub contDiff_const
  have heq : Omega = {z | rho z < 0} := by
    ext z
    simp only [Omega, rho, Set.mem_setOf_eq, sub_neg]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have hfront : frontier Omega = Metric.sphere (0 : E 1) 1 := by
    rw [hball, frontier_ball (0 : E 1) one_ne_zero]
  refine ⟨hopen, hconn, hbdd, rho, hcd, heq, ?_, ?_⟩
  · intro z hz h0
    rw [hfront, Metric.mem_sphere, dist_zero_right] at hz
    have hval := congrArg (fun L : E 1 →L[ℝ] ℝ => L z) ((rho_hasFDerivAt z).fderiv.symm.trans h0)
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      proj_rs_apply, smul_eq_mul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply] at hval
    have hsq := norm_sq_E1 z
    rw [hz] at hsq
    nlinarith
  · intro z hz w hw h1 h2
    rw [hfront, Metric.mem_sphere, dist_zero_right] at hz
    rw [(rho_hasFDerivAt z).fderiv] at h1 h2
    have h1' : 2 * (z 0).re * (w 0).re + 2 * (z 0).im * (w 0).im = 0 := by
      simpa [proj_rs_apply, smul_eq_mul] using h1
    have h2' : 2 * (z 0).re * (-(w 0).im) + 2 * (z 0).im * (w 0).re = 0 := by
      simpa [proj_rs_apply, smul_eq_mul, PiLp.smul_apply,
        Complex.mul_re, Complex.mul_im] using h2
    have hsq := norm_sq_E1 z
    rw [hz] at hsq
    have hre0 : (w 0).re = 0 := by
      linear_combination (w 0).re * hsq + (1 / 2) * (z 0).re * h1' + (1 / 2) * (z 0).im * h2'
    have him0 : (w 0).im = 0 := by
      linear_combination (w 0).im * hsq + (1 / 2) * (z 0).im * h1' - (1 / 2) * (z 0).re * h2'
    exfalso; apply hw
    ext i; fin_cases i
    exact Complex.ext hre0 him0

private noncomputable def phi : E 1 → EReal :=
  fun z => if ‖z‖ < 1 / 2 then (0 : EReal) else ⊤

private lemma phi_usc : UpperSemicontinuousOn phi Omega := by
  intro z _ y hy
  by_cases hz : ‖z‖ < 1 / 2
  · have hopen : IsOpen {w : E 1 | ‖w‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
    have hnhds : {w : E 1 | ‖w‖ < 1 / 2} ∈ 𝓝[Omega] z :=
      nhdsWithin_le_nhds (hopen.mem_nhds hz)
    filter_upwards [hnhds] with w hw
    dsimp only [phi] at hy ⊢
    rw [if_pos hz] at hy
    rw [if_pos hw]
    exact hy
  · dsimp only [phi] at hy
    rw [if_neg hz] at hy
    exact absurd hy (not_lt_of_ge le_top)

private lemma coe_max_ereal (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma circleMean_ofReal {f : ℝ → ℝ} (hf : Continuous f) :
    circleMean (fun θ => (f θ : EReal)) =
      (((∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi) : ℝ) : EReal) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint_pos : IntervalIntegrable (fun θ => max (f θ) 0) volume 0 (2 * Real.pi) :=
    (hf.max continuous_const).intervalIntegrable _ _
  have hint_neg : IntervalIntegrable (fun θ => max (-f θ) 0) volume 0 (2 * Real.pi) :=
    (hf.neg.max continuous_const).intervalIntegrable _ _
  have hlpos : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (f θ : EReal) 0).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), max (f θ) 0) := by
    have hcongr : ∀ θ, (max (f θ : EReal) 0).toENNReal = ENNReal.ofReal (max (f θ) 0) := by
      intro θ
      change (max (f θ : EReal) ((0 : ℝ) : EReal)).toENNReal = ENNReal.ofReal (max (f θ) 0)
      rw [← coe_max_ereal]
      simp [EReal.toENNReal]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_of_le hpi.le,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_pos.1
        (ae_of_all _ fun _ => le_max_right _ _)]
  have hlneg : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-(f θ : EReal)) 0).toENNReal) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), max (-f θ) 0) := by
    have hcongr : ∀ θ, (max (-(f θ : EReal)) 0).toENNReal = ENNReal.ofReal (max (-f θ) 0) := by
      intro θ
      change (max ((-f θ : ℝ) : EReal) ((0 : ℝ) : EReal)).toENNReal = ENNReal.ofReal (max (-f θ) 0)
      rw [← coe_max_ereal]
      simp [EReal.toENNReal]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_of_le hpi.le,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_neg.1
        (ae_of_all _ fun _ => le_max_right _ _)]
  unfold circleMean
  rw [hlpos, hlneg]
  have hIpos : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), max (f θ) 0 :=
    intervalIntegral.integral_nonneg hpi.le (fun _ _ => le_max_right _ _)
  have hIneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), max (-f θ) 0 :=
    intervalIntegral.integral_nonneg hpi.le (fun _ _ => le_max_right _ _)
  rw [← ENNReal.ofReal_div_of_pos hpi, ← ENNReal.ofReal_div_of_pos hpi,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (div_nonneg hIpos hpi.le), max_eq_left (div_nonneg hIneg hpi.le),
    ← EReal.coe_sub]
  congr 1
  rw [← sub_div, ← intervalIntegral.integral_sub hint_pos hint_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rcases le_total 0 (f θ) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma circleMean_mono {f g : ℝ → EReal} (hfg : ∀ θ, f θ ≤ g θ)
    (hg_top : ∃ M : ℝ, ∀ θ, g θ ≤ (M : EReal)) :
    circleMean f ≤ circleMean g := by
  obtain ⟨M, hM⟩ := hg_top
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr hpi).ne'
  have hpos_le :
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (f θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (g θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi) := by
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro θ
    exact EReal.toENNReal_le_toENNReal (max_le_max_right 0 (hfg θ))
  have hneg_le :
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-g θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi) ≤
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-f θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi) := by
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro θ
    exact EReal.toENNReal_le_toENNReal (max_le_max_right 0 (EReal.neg_le_neg_iff.mpr (hfg θ)))
  have hpos_fin :
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (g θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := by
    refine ENNReal.div_ne_top (ne_of_lt ?_) hpi_ne
    have hbd : ∀ θ, (max (g θ) 0).toENNReal ≤ ENNReal.ofReal (max M 0) := by
      intro θ
      have h1 : max (g θ) 0 ≤ ((max M 0 : ℝ) : EReal) := by
        rw [coe_max_ereal]
        exact max_le_max_right 0 (hM θ)
      simpa [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal h1
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (g θ) 0).toENNReal
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (max M 0) := lintegral_mono hbd
      _ = ENNReal.ofReal (max M 0) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := by
            rw [Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  unfold circleMean
  set a := (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (f θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi)
  set b := (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-f θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi)
  set c := (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (g θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi)
  set d := (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (max (-g θ) 0).toENNReal) / ENNReal.ofReal (2 * Real.pi)
  have ha_fin : a ≠ ⊤ := ne_top_of_le_ne_top hpos_fin hpos_le
  by_cases hb : b = ⊤
  · rw [hb, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  · have hd : d ≠ ⊤ := ne_top_of_le_ne_top hb hneg_le
    rw [← EReal.coe_toReal (x := (a : EReal)) (by simp [ha_fin]) (by simp),
        ← EReal.coe_toReal (x := (b : EReal)) (by simp [hb]) (by simp),
        ← EReal.coe_toReal (x := (c : EReal)) (by simp [hpos_fin]) (by simp),
        ← EReal.coe_toReal (x := (d : EReal)) (by simp [hd]) (by simp),
        ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 : (a : EReal).toReal ≤ (c : EReal).toReal := by
      simpa using ENNReal.toReal_mono hpos_fin hpos_le
    have h2 : (d : EReal).toReal ≤ (b : EReal).toReal := by
      simpa using ENNReal.toReal_mono hb hneg_le
    linarith

private lemma integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  rw [integral_cos]; simp

private lemma integral_sin_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  rw [integral_sin]; simp

private lemma integral_cos_sq_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have h : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    intro θ; rw [Real.cos_two_mul]; ring
  simp_rw [h]
  have hcos2 : IntervalIntegrable (fun x : ℝ => Real.cos (2 * x)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hcos2]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) = 0 := by
    have := intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := 2) two_ne_zero
    rw [this, mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring, integral_cos]
    have hs : Real.sin (4 * Real.pi) = 0 := by
      simpa [show (4 : ℝ) * Real.pi = ((4 : ℕ) : ℝ) * Real.pi by norm_num] using Real.sin_nat_mul_pi 4
    simp [hs]
  rw [h2, add_zero]; ring

private lemma integral_cos_cube_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 3 = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u => Real.sin u - Real.sin u ^ 3 / 3) (Real.cos θ ^ 3) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_sin θ).sub (((Real.hasDerivAt_sin θ).pow 3).div_const 3)
    have hsc := Real.sin_sq_add_cos_sq θ
    have heq : Real.cos θ - ((3 : ℕ) : ℝ) * Real.sin θ ^ (3 - 1) * Real.cos θ / 3 = Real.cos θ ^ 3 := by
      norm_num
      linear_combination -Real.cos θ * hsc
    exact heq ▸ h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
  simp

private lemma norm_sq_shift_circle (z w : E 1) (θ : ℝ) :
    ‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 =
      ‖z‖ ^ 2 + ‖w‖ ^ 2 +
      2 * ((z 0).re * (w 0).re + (z 0).im * (w 0).im) * Real.cos θ +
      2 * ((z 0).im * (w 0).re - (z 0).re * (w 0).im) * Real.sin θ := by
  rw [norm_sq_E1, norm_sq_E1, norm_sq_E1]
  have h0 : (z + Complex.exp ((θ : ℂ) * Complex.I) • w) 0 =
      z 0 + Complex.exp ((θ : ℂ) * Complex.I) * w 0 := rfl
  rw [h0, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (w 0).re, sq_nonneg (w 0).im]

private lemma testPSH_isPSH (k : ℕ) :
    IsPSH Omega (fun z => (((k : ℝ) * max (‖z‖ ^ 2 - 1 / 4) 0 : ℝ) : EReal)) := by
  have hcont : Continuous (fun z : E 1 => (k : ℝ) * max (‖z‖ ^ 2 - 1 / 4) 0) :=
    continuous_const.mul (((continuous_norm.pow 2).sub continuous_const).max continuous_const)
  refine ⟨fun _ _ => EReal.coe_ne_top _, (EReal.continuous_coe_iff.mpr hcont).upperSemicontinuous.upperSemicontinuousOn _, ?_⟩
  intro z _ w _
  have hcf : Continuous (fun θ : ℝ => (k : ℝ) * max (‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 - 1 / 4) 0) :=
    hcont.comp (continuous_const.add (((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const))
  rw [circleMean_ofReal hcf, EReal.coe_le_coe_iff]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [le_div_iff₀ hpi]
  rcases le_total (‖z‖ ^ 2 - 1 / 4) 0 with hle | hge
  · rw [max_eq_right hle, mul_zero, zero_mul]
    exact intervalIntegral.integral_nonneg hpi.le (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  · rw [max_eq_left hge]
    have hlow : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        (k : ℝ) * (‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 - 1 / 4) ≤
        (k : ℝ) * max (‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 - 1 / 4) 0 :=
      fun θ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    have hint1 : IntervalIntegrable
        (fun θ : ℝ => (k : ℝ) * (‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 - 1 / 4))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (((continuous_norm.comp
        (continuous_const.add (((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const))).pow 2).sub
        continuous_const)).intervalIntegrable _ _
    have hge_int := intervalIntegral.integral_mono_on hpi.le hint1 (hcf.intervalIntegrable _ _)
      (fun θ hθ => hlow θ (Set.Icc_subset_uIcc hθ))
    have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (k : ℝ) * (‖z + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ^ 2 - 1 / 4) =
        (k : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2 - 1 / 4) * (2 * Real.pi) := by
      simp_rw [norm_sq_shift_circle]
      rw [intervalIntegral.integral_const_mul]
      set A := ‖z‖ ^ 2 + ‖w‖ ^ 2 - 1 / 4
      set B := 2 * ((z 0).re * (w 0).re + (z 0).im * (w 0).im)
      set C := 2 * ((z 0).im * (w 0).re - (z 0).re * (w 0).im)
      have hre : ∀ θ : ℝ,
          ‖z‖ ^ 2 + ‖w‖ ^ 2 + B * Real.cos θ + C * Real.sin θ - 1 / 4 =
          A + B * Real.cos θ + C * Real.sin θ := fun _ => by dsimp only [A]; ring
      simp_rw [hre]
      have hiA : IntervalIntegrable (fun _ : ℝ => A) volume 0 (2 * Real.pi) := intervalIntegrable_const
      have hiB : IntervalIntegrable (fun θ : ℝ => B * Real.cos θ) volume 0 (2 * Real.pi) :=
        (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
      have hiC : IntervalIntegrable (fun θ : ℝ => C * Real.sin θ) volume 0 (2 * Real.pi) :=
        (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hiA.add hiB) hiC, intervalIntegral.integral_add hiA hiB,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos_two_pi, integral_sin_two_pi]
      simp [A]; ring
    have hstep : (k : ℝ) * (‖z‖ ^ 2 - 1 / 4) * (2 * Real.pi) ≤
        (k : ℝ) * (‖z‖ ^ 2 + ‖w‖ ^ 2 - 1 / 4) * (2 * Real.pi) := by
      have hkw : 0 ≤ (k : ℝ) * ‖w‖ ^ 2 * (2 * Real.pi) := by positivity
      linarith
    linarith

private lemma V_eq_top_of_gt_half {z : E 1} (hz1 : 1 / 2 < ‖z‖) (hz2 : ‖z‖ < 1) :
    V Omega phi z = ⊤ := by
  rw [eq_top_iff]
  have hpos : 0 < ‖z‖ ^ 2 - 1 / 4 := by nlinarith
  have hge : ∀ k : ℕ, (((k : ℝ) * (‖z‖ ^ 2 - 1 / 4) : ℝ) : EReal) ≤ V Omega phi z := by
    intro k
    apply le_sSup
    refine ⟨fun y => (((k : ℝ) * max (‖y‖ ^ 2 - 1 / 4) 0 : ℝ) : EReal),
      testPSH_isPSH k, ?_, ?_, ?_⟩
    · intro y _
      by_cases hy : ‖y‖ < 1 / 2
      · have hle : ‖y‖ ^ 2 - 1 / 4 ≤ 0 := by nlinarith [norm_nonneg y]
        dsimp only [phi]
        rw [if_pos hy, max_eq_right hle, mul_zero]
        rfl
      · dsimp only [phi]
        rw [if_neg hy]
        exact le_top
    · refine ⟨(k : ℝ) * (3 / 4), fun y hy => ?_⟩
      rw [EReal.coe_le_coe_iff]
      have hy1 : ‖y‖ < 1 := hy
      have hm : max (‖y‖ ^ 2 - 1 / 4) 0 ≤ 3 / 4 :=
        max_le (by nlinarith [norm_nonneg y]) (by norm_num)
      exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
    · dsimp only
      rw [max_eq_left hpos.le]
  by_contra hlt
  have hne : V Omega phi z ≠ ⊤ := fun h => hlt (by rw [h])
  have hbot : V Omega phi z ≠ ⊥ := by
    intro hb
    have := hge 0
    rw [hb] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.mp this)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, V Omega phi z = (M : EReal) :=
    ⟨(V Omega phi z).toReal, (EReal.coe_toReal hne hbot).symm⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M / (‖z‖ ^ 2 - 1 / 4))
  have hle := hge k
  rw [hM, EReal.coe_le_coe_iff] at hle
  have : M < (k : ℝ) * (‖z‖ ^ 2 - 1 / 4) := (div_lt_iff₀ hpos).mp hk
  linarith

private lemma inv_norm_sq_circle_gt {z : E 1} (hz : 0 < ‖z‖) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ‖z‖ / 4) :
    ‖z‖⁻¹ ^ 2 <
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖⁻¹ ^ 2) /
      (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [lt_div_iff₀ hpi]
  set a := ‖z‖
  set t := ρ / a
  have ht0 : 0 < t := div_pos hρ0 hz
  have ht4 : t ≤ 1 / 4 := (div_le_iff₀ hz).mpr (by linarith)
  have hne0 : z 0 ≠ 0 := by
    intro h0
    have hz0 : a = 0 := by change ‖z‖ = 0; rw [norm_E1, h0, norm_zero]
    linarith
  set α := Complex.arg (z 0)
  have hpolar : z 0 = (a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (z 0)
    simpa [a, α, norm_E1] using h.symm
  have hshift : ∀ θ : ℝ,
      ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖ ^ 2 =
      a ^ 2 * (1 + (t ^ 2 + 2 * t * Real.cos (θ - α))) := by
    intro θ
    rw [norm_E1]
    have h0 : (z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)) 0 =
        (a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * (1 + (t : ℂ) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) := by
      change z 0 + Complex.exp ((θ : ℂ) * Complex.I) * (ρ : ℂ) = _
      rw [hpolar]
      have hexp : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hat : (a : ℂ) * (t : ℂ) = (ρ : ℂ) := by
        dsimp only [t]; push_cast; field_simp [hz.ne']
      calc (a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) * (ρ : ℂ)
          = (a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
              (a : ℂ) * (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) := by
                rw [hat, hexp]; ring
        _ = _ := by ring
    rw [h0, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq (θ - α)
    nlinarith
  have hpoly : ∀ θ : ℝ,
      a⁻¹ ^ 2 * (1 - (t ^ 2 + 2 * t * Real.cos (θ - α)) +
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 2 -
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 3) ≤
      ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖⁻¹ ^ 2 := by
    intro θ
    rw [inv_pow, inv_pow, hshift θ, mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set x := t ^ 2 + 2 * t * Real.cos (θ - α)
    have h1x : 0 < 1 + x := by
      have hc : -1 ≤ Real.cos (θ - α) := Real.neg_one_le_cos _
      dsimp only [x]; nlinarith
    rw [inv_eq_one_div, le_div_iff₀ h1x]
    nlinarith [sq_nonneg (x ^ 2)]
  have hper : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - α) ^ k =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ k := by
    intro k
    have hfp : Function.Periodic (fun u : ℝ => Real.cos u ^ k) (2 * Real.pi) :=
      fun u => by simp [Real.cos_add_two_pi]
    have h1 := hfp.intervalIntegral_add_eq (-α) 0
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - α) ^ k =
        ∫ u in (-α)..(-α + 2 * Real.pi), Real.cos u ^ k := by
      have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => Real.cos u ^ k) α
        (a := (0 : ℝ)) (b := 2 * Real.pi)
      simpa [show 2 * Real.pi - α = -α + 2 * Real.pi by ring] using this
    rw [h2, h1, zero_add]
  have hint_lhs : IntervalIntegrable (fun θ : ℝ =>
      a⁻¹ ^ 2 * (1 - (t ^ 2 + 2 * t * Real.cos (θ - α)) +
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 2 -
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 3)) volume 0 (2 * Real.pi) := by
    have hc : Continuous (fun θ : ℝ => t ^ 2 + 2 * t * Real.cos (θ - α)) :=
      continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
    exact (continuous_const.mul ((((continuous_const.sub hc).add (hc.pow 2)).sub (hc.pow 3)))).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun θ : ℝ =>
      ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖⁻¹ ^ 2)
      volume 0 (2 * Real.pi) := by
    have hne : ∀ θ : ℝ,
        ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖ ≠ 0 := by
      intro θ h0
      have hs := hshift θ
      rw [h0, zero_pow two_ne_zero] at hs
      have hc : -1 ≤ Real.cos (θ - α) := Real.neg_one_le_cos _
      have hpos : 0 < a ^ 2 * (1 + (t ^ 2 + 2 * t * Real.cos (θ - α))) :=
        mul_pos (sq_pos_of_pos hz) (by nlinarith)
      linarith
    have hcont : Continuous (fun θ : ℝ =>
        ‖z + Complex.exp ((θ : ℂ) * Complex.I) • (WithLp.toLp 2 ![(ρ : ℂ)] : E 1)‖⁻¹ ^ 2) :=
      ((continuous_norm.comp (continuous_const.add
        (((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const))).inv₀ hne).pow 2
    exact hcont.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hpi.le hint_lhs hint_rhs (fun θ _ => hpoly θ)
  have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      a⁻¹ ^ 2 * (1 - (t ^ 2 + 2 * t * Real.cos (θ - α)) +
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 2 -
        (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 3) =
      a⁻¹ ^ 2 * (1 + t ^ 2 - 5 * t ^ 4 - t ^ 6) * (2 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul]
    have hexpand : ∀ θ : ℝ,
        1 - (t ^ 2 + 2 * t * Real.cos (θ - α)) +
          (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 2 -
          (t ^ 2 + 2 * t * Real.cos (θ - α)) ^ 3 =
        (1 - t ^ 2 + t ^ 4 - t ^ 6) +
        (-2 * t + 4 * t ^ 3 - 6 * t ^ 5) * Real.cos (θ - α) +
        (4 * t ^ 2 - 12 * t ^ 4) * Real.cos (θ - α) ^ 2 +
        (-8 * t ^ 3) * Real.cos (θ - α) ^ 3 := fun _ => by ring
    simp_rw [hexpand]
    have hi0 : IntervalIntegrable (fun _ : ℝ => 1 - t ^ 2 + t ^ 4 - t ^ 6) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun θ : ℝ => (-2 * t + 4 * t ^ 3 - 6 * t ^ 5) * Real.cos (θ - α))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => (4 * t ^ 2 - 12 * t ^ 4) * Real.cos (θ - α) ^ 2)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 2)).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ => (-8 * t ^ 3) * Real.cos (θ - α) ^ 3)
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_id.sub continuous_const)).pow 3)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
        intervalIntegral.integral_add (hi0.add hi1) hi2,
        intervalIntegral.integral_add hi0 hi1,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hc1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - α) = 0 := by
      simpa [pow_one] using (hper 1).trans (by simpa [pow_one] using integral_cos_two_pi)
    have hc2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - α) ^ 2 = Real.pi :=
      (hper 2).trans integral_cos_sq_two_pi
    have hc3 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - α) ^ 3 = 0 :=
      (hper 3).trans integral_cos_cube_two_pi
    rw [hc1, hc2, hc3, smul_eq_mul, sub_zero]
    ring
  have hstrict : 0 < t ^ 2 - 5 * t ^ 4 - t ^ 6 := by
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    have hfac : t ^ 2 - 5 * t ^ 4 - t ^ 6 = t ^ 2 * (1 - 5 * t ^ 2 - t ^ 4) := by ring
    rw [hfac]
    exact mul_pos (sq_pos_of_pos ht0) (by nlinarith [sq_nonneg (t ^ 2)])
  have ha2 : 0 < a⁻¹ ^ 2 := by positivity
  have hdiff_pos : 0 < a⁻¹ ^ 2 * (t ^ 2 - 5 * t ^ 4 - t ^ 6) * (2 * Real.pi) :=
    mul_pos (mul_pos ha2 hstrict) hpi
  have hgt : a⁻¹ ^ 2 * (2 * Real.pi) < a⁻¹ ^ 2 * (1 + t ^ 2 - 5 * t ^ 4 - t ^ 6) * (2 * Real.pi) := by
    linarith
  linarith

private lemma exists_max_usc_on_compact {K : Set (E 1)} (hK : IsCompact K) (hne : K.Nonempty)
    {v : E 1 → EReal} (hv : UpperSemicontinuousOn v K) :
    ∃ z ∈ K, ∀ w ∈ K, v w ≤ v z := by
  classical
  by_contra hno
  push Not at hno
  let s : EReal := sSup (v '' K)
  have hlt : ∀ z ∈ K, v z < s := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := hno z hz
    exact lt_of_lt_of_le hzw (le_sSup ⟨w, hw, rfl⟩)
  have hopen_cov : ∀ z ∈ K, ∃ (U : Set (E 1)) (c : EReal), IsOpen U ∧ z ∈ U ∧ c < s ∧
      ∀ w ∈ K ∩ U, v w < c := by
    intro z hz
    obtain ⟨c, hzc, hcs⟩ := exists_between (hlt z hz)
    have hnhds := hv z hz c hzc
    rw [_root_.eventually_nhdsWithin_iff, eventually_nhds_iff] at hnhds
    rcases hnhds with ⟨U, hsub, hUopen, hzU⟩
    exact ⟨U, c, hUopen, hzU, hcs, fun w hw => hsub w hw.2 hw.1⟩
  choose U c hUopen hzU hcs hbound using hopen_cov
  let U' : E 1 → Set (E 1) := fun z => if h : z ∈ K then U z h else ∅
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hK.elim_finite_subcover_image (c := U')
    (fun z hz => by simpa [U', hz] using hUopen z hz)
    (fun z hz => Set.mem_biUnion hz (by simpa [U', hz] using hzU z hz))
  let Fs : Finset (E 1) := hFfin.toFinset
  have hFne : Fs.Nonempty := by
    rcases hne with ⟨z0, hz0⟩
    have := hFcov hz0
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨z, hzF, _⟩
    exact ⟨z, hFfin.mem_toFinset.mpr hzF⟩
  let C : EReal := Fs.sup' hFne (fun z => if h : z ∈ K then c z h else ⊥)
  have hC_lt : C < s := by
    rw [Finset.sup'_lt_iff]
    intro z hz
    have hzK : z ∈ K := hFsub (hFfin.mem_toFinset.mp hz)
    simpa [hzK] using hcs z hzK
  have hs_le : s ≤ C := by
    apply sSup_le
    rintro _ ⟨w, hw, rfl⟩
    have hwcov := hFcov hw
    simp only [Set.mem_iUnion] at hwcov
    rcases hwcov with ⟨z, hzF, hwU⟩
    have hzK : z ∈ K := hFsub hzF
    have hwU' : w ∈ U z hzK := by simpa [U', hzK] using hwU
    have hle1 : v w ≤ c z hzK := (hbound z hzK w ⟨hw, hwU'⟩).le
    have hle2 : c z hzK ≤ C := by
      simpa [hzK] using Finset.le_sup' (fun x => if h : x ∈ K then c x h else ⊥)
        (hFfin.mem_toFinset.mpr hzF)
    exact le_trans hle1 hle2
  exact not_lt_of_ge hs_le hC_lt

private lemma psh_le_zero_at_half {u : E 1 → EReal} (hu : IsPSH Omega u)
    (hle : ∀ y ∈ Omega, u y ≤ phi y) (hbdd : ∃ M : ℝ, ∀ y ∈ Omega, u y ≤ (M : EReal)) :
    u (WithLp.toLp 2 ![(1 / 2 : ℂ)]) ≤ 0 := by
  obtain ⟨M0, hM0⟩ := hbdd
  set M := max M0 0 + 1
  have hMpos : 0 < M := by positivity
  have huM : ∀ y ∈ Omega, u y ≤ ((M - 1 : ℝ) : EReal) := by
    intro y hy
    have hleM : M0 ≤ M - 1 := by dsimp only [M]; linarith [le_max_left M0 0]
    exact le_trans (hM0 y hy) (EReal.coe_le_coe_iff.mpr hleM)
  set z0 : E 1 := WithLp.toLp 2 ![(1 / 2 : ℂ)]
  have hz0_norm : ‖z0‖ = 1 / 2 := by rw [norm_E1]; simp [z0]
  have hstep : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      u z0 ≤ ((M * (r⁻¹ ^ 2 - 4) / (r⁻¹ ^ 2 - 16 / 9) : ℝ) : EReal) := by
    intro r hr0 hr2
    set R : ℝ := 3 / 4
    have hden_pos : 0 < r⁻¹ ^ 2 - R⁻¹ ^ 2 := by
      have h1 : R⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 (by dsimp only [R]; linarith)
      have h2 : 0 < R⁻¹ := by dsimp only [R]; positivity
      nlinarith
    let h : E 1 → ℝ := fun z => M * (r⁻¹ ^ 2 - ‖z‖⁻¹ ^ 2) / (r⁻¹ ^ 2 - R⁻¹ ^ 2)
    let A : Set (E 1) := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
    have hA_sub : A ⊆ Omega := fun z hz => by show ‖z‖ < 1; dsimp only [A, R] at hz; linarith [hz.2]
    have hA_comp : IsCompact A := by
      have hclosed : IsClosed A :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      have hsub : A ⊆ Metric.closedBall (0 : E 1) R := fun z hz => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
      exact (isCompact_closedBall (0 : E 1) R).of_isClosed_subset hclosed hsub
    have hz0A : z0 ∈ A := ⟨by rw [hz0_norm]; linarith, by rw [hz0_norm]; norm_num [R]⟩
    have hh_cont : ContinuousOn h A := by
      have hne : ∀ z ∈ A, ‖z‖ ≠ 0 := fun z hz => ne_of_gt (lt_of_lt_of_le hr0 hz.1)
      have hinv : ContinuousOn (fun z : E 1 => ‖z‖⁻¹ ^ 2) A :=
        (continuous_norm.continuousOn.inv₀ hne).pow 2
      exact ((continuousOn_const.mul (continuousOn_const.sub hinv)).div_const _)
    let v : E 1 → EReal := fun z => u z - (h z : EReal)
    have hv_usc : UpperSemicontinuousOn v A := by
      intro z hz c hc
      have htop : u z ≠ ⊤ := hu.1 z (hA_sub hz)
      have hhc : ContinuousWithinAt h A z := hh_cont z hz
      have h_eq : ∀ w, v w = u w + ((-h w : ℝ) : EReal) := fun w => by
        simp [v, sub_eq_add_neg]
      by_cases hbot : u z = ⊥
      · have hnhds1 : ∀ᶠ w in 𝓝[A] z, u w < (c + ((h z - 1 : ℝ) : EReal)) := by
          have hc' : u z < c + ((h z - 1 : ℝ) : EReal) := by
            rw [hbot]
            by_cases hcbot : c = ⊥
            · exfalso; simp [v, hbot, hcbot] at hc
            · exact lt_of_le_of_ne bot_le (by
                intro heq
                have : c = ⊥ := by
                  cases c using EReal.rec with
                  | bot => rfl
                  | top =>
                    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at heq
                    exact absurd heq.symm (ne_of_gt bot_lt_top)
                  | coe x =>
                    rw [← EReal.coe_add] at heq
                    exact absurd heq.symm (EReal.coe_ne_bot _)
                exact hcbot this)
          exact hu.2.1.mono hA_sub z hz _ hc'
        have hnhds2 : ∀ᶠ w in 𝓝[A] z, h z - 1 < h w :=
          hhc.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hnhds1, hnhds2, self_mem_nhdsWithin] with w hw1 hw2 hwA
        rw [h_eq w]
        cases hc_val : c using EReal.rec with
        | bot => exfalso; simp [v, hbot, hc_val] at hc
        | top =>
          rw [← h_eq w]; dsimp only [v]
          cases huw : u w using EReal.rec with
          | bot => simp
          | top => exact absurd huw (hu.1 w (hA_sub hwA))
          | coe x => simp [← EReal.coe_sub]
        | coe x =>
          rw [hc_val] at hw1
          rw [← EReal.coe_add] at hw1
          cases huw : u w using EReal.rec with
          | bot => simp
          | top => simp [huw] at hw1
          | coe y =>
            rw [huw, EReal.coe_lt_coe_iff] at hw1
            rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
            linarith
      · obtain ⟨uz, huz⟩ : ∃ uz : ℝ, u z = (uz : EReal) := ⟨(u z).toReal, (EReal.coe_toReal htop hbot).symm⟩
        have hvz : v z = ((uz - h z : ℝ) : EReal) := by simp [v, huz, EReal.coe_sub]
        rw [hvz] at hc
        obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ((uz - h z + 2 * ε : ℝ) : EReal) < c := by
          cases hc_val : c using EReal.rec with
          | bot => rw [hc_val] at hc; exact absurd hc not_lt_bot
          | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
          | coe x =>
            rw [hc_val, EReal.coe_lt_coe_iff] at hc
            refine ⟨(x - (uz - h z)) / 4, by linarith, ?_⟩
            rw [EReal.coe_lt_coe_iff]; linarith
        have hnhds1 : ∀ᶠ w in 𝓝[A] z, u w < ((uz + ε : ℝ) : EReal) :=
          hu.2.1.mono hA_sub z hz _ (by dsimp only; rw [huz, EReal.coe_lt_coe_iff]; linarith)
        have hnhds2 : ∀ᶠ w in 𝓝[A] z, h z - ε < h w :=
          hhc.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hnhds1, hnhds2] with w hw1 hw2
        cases huw : u w using EReal.rec with
        | bot =>
          have : v w = ⊥ := by simp [v, huw]
          rw [this]
          exact lt_of_le_of_lt bot_le (lt_trans (EReal.bot_lt_coe _) hε)
        | top => simp [huw] at hw1
        | coe y =>
          rw [huw, EReal.coe_lt_coe_iff] at hw1
          have : v w = ((y - h w : ℝ) : EReal) := by simp [v, huw, EReal.coe_sub]
          rw [this]
          exact lt_trans (EReal.coe_lt_coe_iff.mpr (by linarith)) hε
    obtain ⟨zstar, hzstarA, hmax⟩ := exists_max_usc_on_compact hA_comp ⟨z0, hz0A⟩ hv_usc
    have hmax_le_zero : v zstar ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hne_r : ‖zstar‖ ≠ r := by
        intro hr_eq
        have hlt : ‖zstar‖ < 1 / 2 := by linarith
        have hu0 : u zstar ≤ 0 := by
          have h1 := hle zstar (hA_sub hzstarA)
          dsimp only [phi] at h1
          rwa [if_pos hlt] at h1
        have hh0 : h zstar = 0 := by simp [h, hr_eq]
        have hv0 : v zstar ≤ 0 := by simpa [v, hh0] using hu0
        exact not_lt_of_ge hv0 hpos
      have hne_R : ‖zstar‖ ≠ R := by
        intro hR_eq
        have hu1 : u zstar ≤ ((M - 1 : ℝ) : EReal) := huM zstar (hA_sub hzstarA)
        have hh1 : h zstar = M := by
          dsimp only [h]; rw [hR_eq, mul_div_cancel_right₀ _ hden_pos.ne']
        have hv0 : v zstar ≤ 0 := by
          dsimp only [v]; rw [hh1]
          cases huz : u zstar using EReal.rec with
          | bot => simp
          | top => exact absurd huz (hu.1 zstar (hA_sub hzstarA))
          | coe y =>
            rw [huz, EReal.coe_le_coe_iff] at hu1
            rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
            linarith
        exact not_lt_of_ge hv0 hpos
      have hr_lt : r < ‖zstar‖ := lt_of_le_of_ne hzstarA.1 (Ne.symm hne_r)
      have hR_lt : ‖zstar‖ < R := lt_of_le_of_ne hzstarA.2 hne_R
      have htop : u zstar ≠ ⊤ := hu.1 zstar (hA_sub hzstarA)
      have hbot : u zstar ≠ ⊥ := by
        intro hb; simp [v, hb] at hpos
      obtain ⟨uz, huz⟩ : ∃ uz : ℝ, u zstar = (uz : EReal) :=
        ⟨(u zstar).toReal, (EReal.coe_toReal htop hbot).symm⟩
      set c := uz - h zstar
      have hvz : v zstar = (c : EReal) := by simp [v, huz, c, EReal.coe_sub]
      set ρ := min ((‖zstar‖ - r) / 2) (min ((R - ‖zstar‖) / 2) (‖zstar‖ / 4))
      have hρ0 : 0 < ρ :=
        lt_min (div_pos (sub_pos.mpr hr_lt) two_pos)
          (lt_min (div_pos (sub_pos.mpr hR_lt) two_pos) (div_pos (lt_trans hr0 hr_lt) (by norm_num)))
      have hρ4 : ρ ≤ ‖zstar‖ / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hρ_r : ρ < ‖zstar‖ - r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hr_lt))
      have hρ_R : ρ < R - ‖zstar‖ :=
        lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self (sub_pos.mpr hR_lt))
      let w : E 1 := WithLp.toLp 2 ![(ρ : ℂ)]
      have hw_norm : ‖w‖ = ρ := by
        rw [norm_E1]; change ‖(ρ : ℂ)‖ = ρ; rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      have hdisc_A : ∀ t : ℂ, ‖t‖ ≤ 1 → zstar + t • w ∈ A := by
        intro t ht
        have htw : ‖t • w‖ ≤ ρ := by
          rw [norm_smul, hw_norm]; exact mul_le_of_le_one_left hρ0.le ht
        constructor
        · have := norm_sub_norm_le zstar (-(t • w))
          simp only [sub_neg_eq_add, norm_neg] at this
          linarith
        · exact le_trans (norm_add_le _ _) (by linarith)
      have hdisc_Om : ∀ t : ℂ, ‖t‖ ≤ 1 → zstar + t • w ∈ Omega :=
        fun t ht => hA_sub (hdisc_A t ht)
      have hsubmv := hu.2.2 zstar (hA_sub hzstarA) w hdisc_Om
      have hpoint : ∀ θ : ℝ,
          u (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) ≤
          ((h (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) + c : ℝ) : EReal) := by
        intro θ
        have hmem : zstar + Complex.exp ((θ : ℂ) * Complex.I) • w ∈ A :=
          hdisc_A _ (by rw [Complex.norm_exp_ofReal_mul_I])
        have hle' := hmax _ hmem
        rw [hvz] at hle'
        cases huw : u (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd huw (hu.1 _ (hA_sub hmem))
        | coe y =>
          dsimp only [v] at hle'
          rw [huw, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle'
          rw [EReal.coe_le_coe_iff]; linarith
      have hch : Continuous (fun θ : ℝ => h (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) + c) := by
        have hpath : Continuous (fun θ : ℝ => zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) :=
          continuous_const.add (((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const)
        have hmaps : Set.MapsTo (fun θ : ℝ => zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) Set.univ A :=
          fun θ _ => hdisc_A _ (by rw [Complex.norm_exp_ofReal_mul_I])
        exact (hh_cont.comp_continuous hpath (fun θ => hmaps (Set.mem_univ θ))).add continuous_const
      have hM_bdd : ∃ K : ℝ, ∀ θ : ℝ, ((h (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) + c : ℝ) : EReal) ≤ (K : EReal) := by
        refine ⟨M + c, fun θ => ?_⟩
        rw [EReal.coe_le_coe_iff]
        have hmem := hdisc_A (Complex.exp ((θ : ℂ) * Complex.I)) (by rw [Complex.norm_exp_ofReal_mul_I])
        have hinv : R⁻¹ ^ 2 ≤ ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ ^ 2 := by
          have hpos' : 0 < ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖ := lt_of_lt_of_le hr0 hmem.1
          have h1 : R⁻¹ ≤ ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ := inv_anti₀ hpos' hmem.2
          nlinarith [inv_nonneg.mpr (show 0 ≤ R by dsimp only [R]; positivity)]
        have hh_le : h (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) ≤ M := by
          dsimp only [h]
          rw [div_le_iff₀ hden_pos]
          nlinarith
        linarith
      have hmono := circleMean_mono hpoint hM_bdd
      rw [circleMean_ofReal hch] at hmono
      have hle_tot := le_trans hsubmv hmono
      rw [huz, EReal.coe_le_coe_iff] at hle_tot
      have hinv_gt := inv_norm_sq_circle_gt (lt_trans hr0 hr_lt) hρ0 hρ4
      have hpi : 0 < 2 * Real.pi := by positivity
      have hne_circle : ∀ θ : ℝ, ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖ ≠ 0 := by
        intro θ
        have hmem := hdisc_A (Complex.exp ((θ : ℂ) * Complex.I)) (by rw [Complex.norm_exp_ofReal_mul_I])
        exact ne_of_gt (lt_of_lt_of_le hr0 hmem.1)
      have hi_inv : IntervalIntegrable (fun θ : ℝ => ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ ^ 2)
          volume 0 (2 * Real.pi) :=
        (((continuous_norm.comp (continuous_const.add
          (((Complex.continuous_ofReal.mul continuous_const).cexp).smul continuous_const))).inv₀ hne_circle).pow 2).intervalIntegrable _ _
      have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (h (zstar + Complex.exp ((θ : ℂ) * Complex.I) • w) + c)) / (2 * Real.pi) =
          M * (r⁻¹ ^ 2 - (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ ^ 2) / (2 * Real.pi)) /
            (r⁻¹ ^ 2 - R⁻¹ ^ 2) + c := by
        dsimp only [h]
        rw [intervalIntegral.integral_add
          (((intervalIntegrable_const.sub hi_inv).const_mul M).div_const _) intervalIntegrable_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const hi_inv,
          intervalIntegral.integral_const, intervalIntegral.integral_const]
        simp only [smul_eq_mul, sub_zero]
        set Ival := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ ^ 2
        field_simp [hpi.ne', hden_pos.ne']
      rw [hint_eq] at hle_tot
      have hlt_h : M * (r⁻¹ ^ 2 - (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖zstar + Complex.exp ((θ : ℂ) * Complex.I) • w‖⁻¹ ^ 2) / (2 * Real.pi)) /
          (r⁻¹ ^ 2 - R⁻¹ ^ 2) < h zstar := by
        dsimp only [h]
        apply div_lt_div_of_pos_right _ hden_pos
        exact mul_lt_mul_of_pos_left (by linarith) hMpos
      have : uz = h zstar + c := by dsimp only [c]; ring
      linarith
    have hvz0 : v z0 ≤ 0 := le_trans (hmax z0 hz0A) hmax_le_zero
    have hhz0 : h z0 = M * (r⁻¹ ^ 2 - 4) / (r⁻¹ ^ 2 - 16 / 9) := by
      dsimp only [h, R]; rw [hz0_norm]; norm_num
    dsimp only [v] at hvz0
    rw [hhz0] at hvz0
    cases huz0 : u z0 using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd huz0 (hu.1 z0 (hA_sub hz0A))
    | coe y =>
      rw [huz0, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hvz0
      rw [EReal.coe_le_coe_iff]; linarith
  cases huz0 : u z0 using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd huz0 (hu.1 z0 (by show ‖z0‖ < 1; rw [hz0_norm]; norm_num))
  | coe y =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra hypos
    push Not at hypos
    have htend : Tendsto (fun r : ℝ => M * (r⁻¹ ^ 2 - 4) / (r⁻¹ ^ 2 - 16 / 9))
        (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun r : ℝ => M * (r⁻¹ ^ 2 - 4) / (r⁻¹ ^ 2 - 16 / 9)) (1 / 2) := by
        have h1 : ContinuousAt (fun r : ℝ => r⁻¹ ^ 2) (1 / 2) :=
          (continuousAt_inv₀ (by norm_num)).pow 2
        refine (continuousAt_const.mul (h1.sub continuousAt_const)).div
          (h1.sub continuousAt_const) (by norm_num)
      have hval : M * ((1 / 2 : ℝ)⁻¹ ^ 2 - 4) / ((1 / 2 : ℝ)⁻¹ ^ 2 - 16 / 9) = 0 := by norm_num
      rw [← hval]
      exact hcont.continuousWithinAt
    have hev : ∀ᶠ r in 𝓝[<] (1 / 2 : ℝ), M * (r⁻¹ ^ 2 - 4) / (r⁻¹ ^ 2 - 16 / 9) < y :=
      htend.eventually (Iio_mem_nhds hypos)
    have hev2 : ∀ᶠ r in 𝓝[<] (1 / 2 : ℝ), 0 < r ∧ r < 1 / 2 :=
      Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
        self_mem_nhdsWithin
    obtain ⟨r, hr_lt, hr0, hr2⟩ := (hev.and hev2).exists
    have hle' := hstep r hr0 hr2
    rw [huz0, EReal.coe_le_coe_iff] at hle'
    linarith

private lemma V_half_le_zero : V Omega phi (WithLp.toLp 2 ![(1 / 2 : ℂ)]) ≤ 0 := by
  apply sSup_le
  rintro _ ⟨u, hu, hle, hbdd, rfl⟩
  exact psh_le_zero_at_half hu hle hbdd

end OMA.P_mo_383425

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383425.main) := by
  intro hmain
  have husc := hmain 1 OMA.P_mo_383425.Omega OMA.P_mo_383425.phi
    OMA.P_mo_383425.omega_strictlyPseudoconvex OMA.P_mo_383425.phi_usc
  let z0 : OMA.S_mo_383425.E 1 := WithLp.toLp 2 ![(1 / 2 : ℂ)]
  have hz0 : z0 ∈ OMA.P_mo_383425.Omega := by
    show ‖z0‖ < 1
    rw [OMA.P_mo_383425.norm_E1]; simp [z0]; norm_num
  have hlt : OMA.S_mo_383425.V OMA.P_mo_383425.Omega OMA.P_mo_383425.phi z0 < (1 : EReal) :=
    lt_of_le_of_lt OMA.P_mo_383425.V_half_le_zero (by norm_num)
  have hnhds := husc z0 hz0 (1 : EReal) hlt
  rw [_root_.eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨ε, hε0, hε⟩ := hnhds
  let δ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  let z1 : OMA.S_mo_383425.E 1 := WithLp.toLp 2 ![((1 / 2 + δ : ℝ) : ℂ)]
  have hz1_norm : ‖z1‖ = 1 / 2 + δ := by
    rw [OMA.P_mo_383425.norm_E1]
    change ‖((1 / 2 + δ : ℝ) : ℂ)‖ = 1 / 2 + δ
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz1_Om : z1 ∈ OMA.P_mo_383425.Omega := by
    show ‖z1‖ < 1; rw [hz1_norm]; linarith
  have hdist : dist z1 z0 < ε := by
    rw [dist_eq_norm, OMA.P_mo_383425.norm_E1]
    have hsub : (z1 - z0) 0 = (δ : ℂ) := by
      change ((1 / 2 + δ : ℝ) : ℂ) - (1 / 2 : ℂ) = (δ : ℂ)
      push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    exact hδ_lt_ε
  have htop : OMA.S_mo_383425.V OMA.P_mo_383425.Omega OMA.P_mo_383425.phi z1 = ⊤ :=
    OMA.P_mo_383425.V_eq_top_of_gt_half (by rw [hz1_norm]; linarith) (by rw [hz1_norm]; linarith)
  have hcontra := hε hdist hz1_Om
  dsimp only at hcontra
  rw [htop] at hcontra
  exact not_top_lt hcontra
