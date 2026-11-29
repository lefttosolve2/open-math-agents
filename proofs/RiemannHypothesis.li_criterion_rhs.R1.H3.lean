import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Proof of `RiemannHypothesis.li_criterion_rhs.R1.H3`

Proves Hadamard's convergence bound `Summable fun ρ : nontrivialPosZeros => ‖ρ.1‖⁻¹ ^ 2`
via a global factorial growth bound on `completedRiemannZeta₀` and Jensen's inequality.
-/

section

open Complex Real Set Filter MeasureTheory HurwitzZeta Metric MeromorphicOn

/-- Entire completed Riemann xi-function: `ξ(s) = s (1 - s) Λ₀(s) - 1 = s (1 - s) Λ(s)`. -/
private noncomputable def xi (s : ℂ) : ℂ :=
  s * (1 - s) * completedRiemannZeta₀ s - 1

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  exact ((differentiable_id.mul ((differentiable_const 1).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub (differentiable_const 1)

private lemma xi_analyticOnNhd (S : Set ℂ) : AnalyticOnNhd ℂ xi S :=
  (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ S)

private lemma xi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (1 - s) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp
  ring

private lemma xi_eq_zero_of_mem {ρ : ℂ} (hρ : ρ ∈ RiemannHypothesis.nontrivialPosZeros) :
    xi ρ = 0 := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    have := hρ.1
    rw [h, zero_re] at this
    exact lt_irrefl 0 this
  have hρ1 : ρ ≠ 1 := by
    intro h
    have := hρ.2.1
    rw [h, one_re] at this
    exact lt_irrefl 1 this
  have hζ : riemannZeta ρ = 0 := hρ.2.2.2
  rw [riemannZeta_def_of_ne_zero hρ0] at hζ
  have hΓ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hρ.1
  have hΛ : completedRiemannZeta ρ = 0 := by
    rwa [div_eq_zero_iff, or_iff_left hΓ] at hζ
  rw [xi_eq_mul_completedRiemannZeta hρ0 hρ1, hΛ, mul_zero]

private lemma xi_two_ne_zero : xi 2 ≠ 0 := by
  rw [xi_eq_mul_completedRiemannZeta (by norm_num) (by norm_num)]
  have hζ2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hΛ2 : completedRiemannZeta 2 ≠ 0 := by
    intro h
    rw [riemannZeta_def_of_ne_zero (by norm_num), h, zero_div] at hζ2
    exact hζ2 rfl
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) hΛ2

/-- Exponential decay bound for the theta kernel `evenKernel 0 x - 1` on `[1, ∞)`. -/
private lemma evenKernel_zero_sub_one_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ evenKernel 0 x - 1 ∧ evenKernel 0 x - 1 ≤ 4 * Real.exp (-Real.pi * x) := by
  rw [evenKernel_eq_cosKernel_of_zero]
  have hx0 : 0 < x := by linarith
  have hsum : HasSum (fun n : ℕ ↦ 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x))
      (cosKernel 0 x - 1) := by
    simpa [QuotientAddGroup.mk_zero] using hasSum_nat_cosKernel₀ 0 hx0
  constructor
  · rw [← hsum.tsum_eq]
    exact tsum_nonneg fun n ↦ by positivity
  · set q : ℝ := Real.exp (-Real.pi * x)
    have hq_nonneg : 0 ≤ q := Real.exp_nonneg _
    have hpi_x : 1 ≤ Real.pi * x := by
      have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hexp_ge : (2 : ℝ) ≤ Real.exp (Real.pi * x) := by
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ Real.exp 1 := Real.add_one_le_exp 1
        _ ≤ Real.exp (Real.pi * x) := Real.exp_le_exp.mpr hpi_x
    have hq_le : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) hexp_ge
    have hq_lt : q < 1 := by linarith
    have hgeom : HasSum (fun n : ℕ ↦ (2 * q) * q ^ n) ((2 * q) * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq_nonneg hq_lt).mul_left (2 * q)
    have hterm : ∀ n : ℕ, 2 * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * x) ≤ (2 * q) * q ^ n := by
      intro n
      have hpow : q * q ^ n = Real.exp (-Real.pi * ((n : ℝ) + 1) * x) := by
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [mul_assoc 2 q (q ^ n), hpow]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hn : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hpix_pos : 0 ≤ Real.pi * x := by linarith
      nlinarith
    have hle : cosKernel 0 x - 1 ≤ (2 * q) * (1 - q)⁻¹ := hasSum_le hterm hsum hgeom
    have hinv : (1 - q)⁻¹ ≤ 2 := by
      have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
      calc (1 - q)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1q
        _ = 2 := by norm_num
    nlinarith

/-- Right-tail kernel supported on `(1, ∞)`. -/
private noncomputable def g1 (x : ℝ) : ℂ :=
  Set.indicator (Ioi 1) (fun t ↦ ((evenKernel 0 t - 1 : ℝ) : ℂ)) x

private lemma g1_aestronglyMeasurable :
    AEStronglyMeasurable g1 (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((evenKernel 0 t - 1 : ℝ) : ℂ)) (Ioi 0) :=
    continuous_ofReal.comp_continuousOn ((continuousOn_evenKernel 0).sub continuousOn_const)
  exact (hcont.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi

private lemma mellinConvergent_g1_and_bound (z : ℂ) {N : ℕ} (hN : z.re - 1 ≤ (N : ℝ)) :
    MellinConvergent g1 z ∧ ‖mellin g1 z‖ ≤ 4 * (N.factorial : ℝ) := by
  have hdom_int : IntegrableOn (fun x : ℝ ↦ 4 * (Real.exp (-x) * x ^ (((N : ℝ) + 1) - 1)))
      (Ioi 0) :=
    (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (N : ℝ) + 1)).const_mul 4
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • g1 x)
      (volume.restrict (Ioi 0)) := by
    refine ((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
      continuousAt_ofReal_cpow_const t (z - 1) (Or.inr ht.ne')).aestronglyMeasurable
      measurableSet_Ioi).smul g1_aestronglyMeasurable
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (z - 1) • g1 x‖ ≤ 4 * (Real.exp (-x) * x ^ (((N : ℝ) + 1) - 1)) := by
    intro x hx
    have hxpos : 0 < x := hx
    by_cases hx1 : 1 < x
    · have hb := evenKernel_zero_sub_one_bounds hx1.le
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re]
      simp only [g1, indicator_of_mem (mem_Ioi.mpr hx1), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb.1]
      have hxp : x ^ (z.re - 1) ≤ x ^ (((N : ℝ) + 1) - 1) := by
        rw [add_sub_cancel_right]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le hN
      have hexp : Real.exp (-Real.pi * x) ≤ Real.exp (-x) := by
        apply Real.exp_le_exp.mpr
        have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        nlinarith
      have h1 : x ^ (z.re - 1) * (evenKernel 0 x - 1) ≤
          x ^ (((N : ℝ) + 1) - 1) * (4 * Real.exp (-x)) := by
        refine mul_le_mul hxp (hb.2.trans ?_) hb.1 (Real.rpow_nonneg hxpos.le _)
        linarith
      linarith
    · simp only [g1, indicator_of_notMem (show x ∉ Ioi 1 from hx1), smul_zero, norm_zero]
      positivity
  have hmc : MellinConvergent g1 z := by
    refine hdom_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpt x hx
  refine ⟨hmc, ?_⟩
  have hle : ‖mellin g1 z‖ ≤ ∫ x in Ioi (0 : ℝ), 4 * (Real.exp (-x) * x ^ (((N : ℝ) + 1) - 1)) := by
    refine MeasureTheory.norm_integral_le_of_norm_le hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hpt x hx
  have hgam : ∫ x in Ioi (0 : ℝ), 4 * (Real.exp (-x) * x ^ (((N : ℝ) + 1) - 1)) =
      4 * (N.factorial : ℝ) := by
    rw [integral_const_mul, ← Real.Gamma_eq_integral (by positivity), Real.Gamma_nat_eq_factorial]
  linarith

private lemma f_modif_eq_g1_add {x : ℝ} (hx : 0 < x) :
    (hurwitzEvenFEPair 0).f_modif x = g1 x + (x : ℂ) ^ (-(1 / 2 : ℂ)) • g1 x⁻¹ := by
  set P := hurwitzEvenFEPair 0
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have h1x : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hx1
    have hnot : x ∉ Ioi (1 : ℝ) := notMem_Ioi.mpr hx1.le
    have hfe := P.hf_modif_FE x⁻¹ (inv_pos.mpr hx)
    rw [one_div, inv_inv] at hfe
    have hsymm : P.symm = P := hurwitzEvenFEPair_zero_symm
    have hg_eq : P.g_modif x⁻¹ = P.f_modif x⁻¹ := by
      change P.symm.f_modif x⁻¹ = P.f_modif x⁻¹
      rw [hsymm]
    have hfm_inv : P.f_modif x⁻¹ = g1 x⁻¹ := by
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h1x),
        indicator_of_notMem (notMem_Ioo_of_ge h1x.le), add_zero, g1, P, hurwitzEvenFEPair,
        Function.comp_apply, ↓reduceIte, ofReal_sub, ofReal_one]
    rw [hfe, hg_eq, hfm_inv]
    simp only [g1, indicator_of_notMem hnot, zero_add, P, hurwitzEvenFEPair, one_mul]
    congr 1
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, Complex.ofReal_cpow hx.le]
    norm_num
  · simp only [WeakFEPair.f_modif, Pi.add_apply, g1, inv_one,
      indicator_of_notMem (notMem_Ioi.mpr le_rfl),
      indicator_of_notMem (notMem_Ioo_of_ge le_rfl), add_zero, smul_zero]
  · have h1x : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
    have hnot : x⁻¹ ∉ Ioi (1 : ℝ) := notMem_Ioi.mpr h1x.le
    simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr hx1),
      indicator_of_notMem (notMem_Ioo_of_ge hx1.le), add_zero, g1, indicator_of_notMem hnot,
      smul_zero, P, hurwitzEvenFEPair, Function.comp_apply, ↓reduceIte, ofReal_sub, ofReal_one]

private lemma completedRiemannZeta₀_eq_mellin_g1 (s : ℂ) :
    completedRiemannZeta₀ s = (mellin g1 (s / 2) + mellin g1 ((1 - s) / 2)) / 2 := by
  set P := hurwitzEvenFEPair 0
  change (P.Λ₀ (s / 2)) / 2 = _
  congr 1
  change mellin P.f_modif (s / 2) = mellin g1 (s / 2) + mellin g1 ((1 - s) / 2)
  have hmc_P : MellinConvergent P.f_modif (s / 2) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  have hmc_g1 : MellinConvergent g1 (s / 2) :=
    (mellinConvergent_g1_and_bound (s / 2) (Nat.le_ceil _)).1
  have hsub := (hasMellin_sub hmc_P hmc_g1).2
  have hcongr : mellin (fun t ↦ P.f_modif t - g1 t) (s / 2) =
      mellin (fun t ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) • g1 t⁻¹) (s / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    dsimp only [P]
    rw [f_modif_eq_g1_add ht, add_sub_cancel_left]
  have hshift : mellin (fun t ↦ (t : ℂ) ^ (-(1 / 2 : ℂ)) • g1 t⁻¹) (s / 2) =
      mellin g1 ((1 - s) / 2) := by
    rw [mellin_cpow_smul, mellin_comp_inv]
    congr 1
    ring
  linear_combination hsub.symm + hcongr + hshift

private lemma norm_completedRiemannZeta₀_le (s : ℂ) {N : ℕ}
    (h1 : s.re / 2 - 1 ≤ (N : ℝ)) (h2 : (1 - s.re) / 2 - 1 ≤ (N : ℝ)) :
    ‖completedRiemannZeta₀ s‖ ≤ 4 * (N.factorial : ℝ) := by
  rw [completedRiemannZeta₀_eq_mellin_g1]
  have hb1 : ‖mellin g1 (s / 2)‖ ≤ 4 * (N.factorial : ℝ) := by
    refine (mellinConvergent_g1_and_bound (s / 2) ?_).2
    simpa using h1
  have hb2 : ‖mellin g1 ((1 - s) / 2)‖ ≤ 4 * (N.factorial : ℝ) := by
    refine (mellinConvergent_g1_and_bound ((1 - s) / 2) ?_).2
    simpa using h2
  calc ‖(mellin g1 (s / 2) + mellin g1 ((1 - s) / 2)) / 2‖
      = ‖mellin g1 (s / 2) + mellin g1 ((1 - s) / 2)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖mellin g1 (s / 2)‖ + ‖mellin g1 ((1 - s) / 2)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (4 * (N.factorial : ℝ) + 4 * (N.factorial : ℝ)) / 2 := by linarith
    _ = 4 * (N.factorial : ℝ) := by ring

/-- Global growth bound on `ξ` on spheres centered at `2` of radius `R ≥ 4`. -/
private lemma norm_xi_le_on_sphere {R : ℝ} (hR : 4 ≤ R) {z : ℂ} (hz : z ∈ sphere (2 : ℂ) R) :
    ‖xi z‖ ≤ Real.exp (2 * R * Real.log R) := by
  have hz_dist : ‖z - 2‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
  have hz_norm : ‖z‖ ≤ R + 2 := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = R + 2 := by rw [hz_dist, Complex.norm_ofNat]
  have h1z_norm : ‖1 - z‖ ≤ R + 3 := by
    calc ‖1 - z‖ = ‖(1 : ℂ) + (-z)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖-z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one, norm_neg]
      _ ≤ R + 3 := by linarith
  set N : ℕ := Nat.ceil ((R + 2) / 2)
  have hN_ge : (R + 2) / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ R := by
    have hlt : (N : ℝ) < (R + 2) / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hre_abs : |z.re| ≤ R + 2 := (Complex.abs_re_le_norm z).trans hz_norm
  have h1 : z.re / 2 - 1 ≤ (N : ℝ) := by
    have := (abs_le.mp hre_abs).2
    linarith
  have h2 : (1 - z.re) / 2 - 1 ≤ (N : ℝ) := by
    have := (abs_le.mp hre_abs).1
    linarith
  have hΛ : ‖completedRiemannZeta₀ z‖ ≤ 4 * (N.factorial : ℝ) :=
    norm_completedRiemannZeta₀_le z h1 h2
  have hfac : (N.factorial : ℝ) ≤ Real.exp (R * Real.log R) := by
    have h1' : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    have h2' : (N : ℝ) ^ N ≤ R ^ N := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le N
    have hRpos : 0 < R := by linarith
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have h3' : R ^ N = Real.exp ((N : ℝ) * Real.log R) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRpos, mul_comm]
    have h4' : Real.exp ((N : ℝ) * Real.log R) ≤ Real.exp (R * Real.log R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hN_le hlogR)
    linarith
  have hpoly : 4 * (R + 2) * (R + 3) + 1 ≤ R ^ 4 := by
    nlinarith [sq_nonneg (R - 4)]
  have hR4 : R ^ 4 ≤ Real.exp (R * Real.log R) := by
    have hRpos : 0 < R := by linarith
    have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hpow : R ^ (4 : ℕ) = Real.exp ((4 : ℝ) * Real.log R) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRpos, mul_comm]
      norm_num
    rw [hpow]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR hlogR)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (R * Real.log R) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  have hxi_le : ‖xi z‖ ≤ (4 * (R + 2) * (R + 3) + 1) * Real.exp (R * Real.log R) := by
    unfold xi
    have hmul : ‖z * (1 - z) * completedRiemannZeta₀ z‖ ≤
        4 * (R + 2) * (R + 3) * Real.exp (R * Real.log R) := by
      rw [norm_mul, norm_mul]
      have h12 : ‖z‖ * ‖1 - z‖ ≤ (R + 2) * (R + 3) :=
        mul_le_mul hz_norm h1z_norm (norm_nonneg _) (by linarith)
      have h3 : ‖completedRiemannZeta₀ z‖ ≤ 4 * Real.exp (R * Real.log R) := by linarith
      have := mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      linarith
    calc ‖z * (1 - z) * completedRiemannZeta₀ z - 1‖
        ≤ ‖z * (1 - z) * completedRiemannZeta₀ z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 * (R + 2) * (R + 3) * Real.exp (R * Real.log R) + 1 := by rw [norm_one]; linarith
      _ ≤ 4 * (R + 2) * (R + 3) * Real.exp (R * Real.log R) + 1 * Real.exp (R * Real.log R) := by
          linarith
      _ = (4 * (R + 2) * (R + 3) + 1) * Real.exp (R * Real.log R) := by ring
  calc ‖xi z‖ ≤ (4 * (R + 2) * (R + 3) + 1) * Real.exp (R * Real.log R) := hxi_le
    _ ≤ R ^ 4 * Real.exp (R * Real.log R) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ ≤ Real.exp (R * Real.log R) * Real.exp (R * Real.log R) :=
        mul_le_mul_of_nonneg_right hR4 (Real.exp_nonneg _)
    _ = Real.exp (2 * R * Real.log R) := by rw [← Real.exp_add]; congr 1; ring

/-- Every zero of `xi` inside `closedBall 2 r` has divisor value at least `1`. -/
private lemma one_le_divisor_xi {r : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 : ℂ) r)
    (hxi0 : xi z = 0) :
    (1 : ℤ) ≤ MeromorphicOn.divisor xi (closedBall (2 : ℂ) r) z := by
  have han : AnalyticOnNhd ℂ xi (closedBall (2 : ℂ) r) := xi_analyticOnNhd _
  rw [AnalyticOnNhd.divisor_apply han hz]
  have hne_top : analyticOrderAt xi z ≠ ⊤ := by
    have h2 : analyticOrderAt xi 2 ≠ ⊤ := by
      rw [(xi_analyticOnNhd univ 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr xi_two_ne_zero]
      exact ENat.zero_ne_top
    exact (xi_analyticOnNhd univ).analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 2) (mem_univ z) h2
  have hne_zero : analyticOrderAt xi z ≠ 0 :=
    (xi_analyticOnNhd univ z (mem_univ _)).analyticOrderAt_ne_zero.mpr hxi0
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hm]
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    exact hne_zero hm.symm
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  change (1 : ℤ) ≤ (((m : ℕ) : ℤ) : WithTop ℤ).untop₀
  rw [WithTop.untop₀_coe]
  exact_mod_cast hm1

/-- Dyadic zero-counting bound from Jensen's inequality. -/
private lemma card_zeros_closedBall_dyadic (k : ℕ) (s : Finset ℂ)
    (hs : ∀ z ∈ s, z ∈ closedBall (2 : ℂ) ((2 : ℝ) ^ (k + 2)) ∧ xi z = 0) :
    (s.card : ℝ) ≤ (16 * ((k : ℝ) + 3) + max 0 (-Real.log ‖xi 2‖ / Real.log 2)) *
      (2 : ℝ) ^ k := by
  set r : ℝ := (2 : ℝ) ^ (k + 2)
  set R : ℝ := (2 : ℝ) ^ (k + 3)
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hR_ge4 : 4 ≤ R := by
    dsimp only [R]
    have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (k + 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hr_lt_R : |r| < |R| := by
    rw [abs_of_pos hr_pos, abs_of_pos hR_pos]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hM : 1 ≤ Real.exp (2 * R * Real.log R) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := (2 : ℂ)) (r := r) (R := R)
    (M := Real.exp (2 * R * Real.log R)) (f := xi)
    (by rwa [abs_of_pos hr_pos]) hr_lt_R hM (xi_analyticOnNhd _) xi_two_ne_zero
    (fun z hz ↦ by
      rw [abs_of_pos hR_pos] at hz
      exact norm_xi_le_on_sphere hR_ge4 hz)
  have hfin_supp : (MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|)).support.Finite :=
    (MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|)).finiteSupport (isCompact_closedBall _ _)
  have hcard_le_div : (s.card : ℤ) ≤ ∑ᶠ u, MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|) u := by
    rw [finsum_eq_sum _ hfin_supp]
    have hsub : s ⊆ hfin_supp.toFinset := by
      intro z hz
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      have h1 : (1 : ℤ) ≤ MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|) z := by
        rw [abs_of_pos hr_pos]
        exact one_le_divisor_xi (hs z hz).1 (hs z hz).2
      omega
    calc (s.card : ℤ) = ∑ _z ∈ s, (1 : ℤ) := by simp
      _ ≤ ∑ z ∈ s, MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|) z := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [abs_of_pos hr_pos]
          exact one_le_divisor_xi (hs z hz).1 (hs z hz).2
      _ ≤ ∑ z ∈ hfin_supp.toFinset, MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|) z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ ?_
          exact AnalyticOnNhd.divisor_nonneg (xi_analyticOnNhd _) z
  have hcard_le : (s.card : ℝ) ≤
      Real.log (Real.exp (2 * R * Real.log R) / ‖xi 2‖) / Real.log (R / r) := by
    have hcast : (s.card : ℝ) ≤ ((∑ᶠ u, MeromorphicOn.divisor xi (closedBall (2 : ℂ) |r|) u : ℤ) : ℝ) := by
      exact_mod_cast hcard_le_div
    exact hcast.trans hjensen
  have hRr : R / r = 2 := by
    dsimp only [r, R]
    rw [pow_succ]
    field_simp
  have hlogR : Real.log R = ((k : ℝ) + 3) * Real.log 2 := by
    dsimp only [R]
    rw [Real.log_pow]
    push_cast
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs : Real.log (Real.exp (2 * R * Real.log R) / ‖xi 2‖) / Real.log (R / r) =
      16 * ((k : ℝ) + 3) * (2 : ℝ) ^ k + (-Real.log ‖xi 2‖ / Real.log 2) := by
    rw [hRr, Real.log_div (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr xi_two_ne_zero),
      Real.log_exp, hlogR]
    have hR_eq : R = 8 * (2 : ℝ) ^ k := by
      dsimp only [R]
      rw [pow_add]
      ring
    rw [hR_eq]
    field_simp [hlog2_pos.ne']
    ring
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hC_le : -Real.log ‖xi 2‖ / Real.log 2 ≤
      max 0 (-Real.log ‖xi 2‖ / Real.log 2) * (2 : ℝ) ^ k := by
    calc -Real.log ‖xi 2‖ / Real.log 2
        ≤ max 0 (-Real.log ‖xi 2‖ / Real.log 2) := le_max_right _ _
      _ ≤ max 0 (-Real.log ‖xi 2‖ / Real.log 2) * (2 : ℝ) ^ k :=
          le_mul_of_one_le_right (le_max_left _ _) h2k_ge1
  linarith

private lemma nat_add_one_le_two_mul_three_halves_pow (k : ℕ) :
    (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · push_cast at ih ⊢
      rw [pow_succ]
      nlinarith

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1.H3 := by
  classical
  -- Small zeros inside `closedBall 0 2` form a fixed finite set.
  have hsmall_fin :
      ({ρ : RiemannHypothesis.nontrivialPosZeros | ‖ρ.1‖ ≤ 2}).Finite := by
    have hcomp : (closedBall (0 : ℂ) 2 ∩ riemannZetaZeros).Finite :=
      (isCompact_closedBall (0 : ℂ) 2).inter_riemannZetaZeros_finite
    refine hcomp.preimage (Subtype.val_injective.injOn) |>.subset ?_
    intro ρ hρ
    exact ⟨by simpa [mem_closedBall, dist_eq_norm] using hρ, ρ.2.2.2.2⟩
  set F0 : Finset RiemannHypothesis.nontrivialPosZeros := hsmall_fin.toFinset
  set C1 : ℝ := max 0 (-Real.log ‖xi 2‖ / Real.log 2)
  have hC1_nonneg : 0 ≤ C1 := le_max_left _ _
  -- Geometric majorant for dyadic shells `k : ℕ`.
  have hgeom_sum : Summable (fun k : ℕ ↦ (96 + C1) * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (96 + C1)
  refine summable_of_sum_le (c := (∑ ρ ∈ F0, ‖ρ.1‖⁻¹ ^ 2) +
      ∑' k : ℕ, (96 + C1) * (3 / 4 : ℝ) ^ k) (fun ρ ↦ by positivity) fun u ↦ ?_
  set u_small := u.filter (fun ρ ↦ ‖ρ.1‖ ≤ 2)
  set u_large := u.filter (fun ρ ↦ ¬ ‖ρ.1‖ ≤ 2)
  have hsplit : ∑ ρ ∈ u, ‖ρ.1‖⁻¹ ^ 2 =
      (∑ ρ ∈ u_small, ‖ρ.1‖⁻¹ ^ 2) + (∑ ρ ∈ u_large, ‖ρ.1‖⁻¹ ^ 2) := by
    exact (Finset.sum_filter_add_sum_filter_not u (fun ρ ↦ ‖ρ.1‖ ≤ 2) _).symm
  rw [hsplit]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ ↦ by positivity)
    intro ρ hρ
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hρ).2
  · let shell : RiemannHypothesis.nontrivialPosZeros → ℕ := fun ρ ↦ Nat.log 2 ⌊‖ρ.1‖⌋₊
    let K : ℕ := u_large.sup shell + 1
    have hmaps : ∀ ρ ∈ u_large, shell ρ ∈ Finset.range K := by
      intro ρ hρ
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := shell) hρ))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hshell_le : ∀ k ∈ Finset.range K,
        ∑ ρ ∈ u_large.filter (fun ρ ↦ shell ρ = k), ‖ρ.1‖⁻¹ ^ 2 ≤
          (96 + C1) * (3 / 4 : ℝ) ^ k := by
      intro k _
      set uk := u_large.filter (fun ρ ↦ shell ρ = k)
      have hterm : ∀ ρ ∈ uk, ‖ρ.1‖⁻¹ ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
        intro ρ hρ
        have hgt2 : 2 < ‖ρ.1‖ := not_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
        have hfl_ne : ⌊‖ρ.1‖⌋₊ ≠ 0 := by
          have : 2 ≤ ⌊‖ρ.1‖⌋₊ := Nat.le_floor (by push_cast; linarith)
          omega
        have hk_eq : Nat.log 2 ⌊‖ρ.1‖⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have hpow_le : (2 : ℝ) ^ k ≤ ‖ρ.1‖ := by
          have hnat : 2 ^ k ≤ ⌊‖ρ.1‖⌋₊ := hk_eq ▸ Nat.pow_log_le_self 2 hfl_ne
          exact (by exact_mod_cast hnat : (2 : ℝ) ^ k ≤ (⌊‖ρ.1‖⌋₊ : ℝ)).trans
            (Nat.floor_le (norm_nonneg _))
        have hinv : ‖ρ.1‖⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) hpow_le
        calc ‖ρ.1‖⁻¹ ^ 2 ≤ (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
              exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2
          _ = (1 / 4 : ℝ) ^ k := by
              rw [inv_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div, inv_pow]
              norm_num
      have hsub_zeros : ∀ z ∈ uk.image Subtype.val,
          z ∈ closedBall (2 : ℂ) ((2 : ℝ) ^ (k + 2)) ∧ xi z = 0 := by
        intro z hz
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
        have hk_eq : Nat.log 2 ⌊‖ρ.1‖⌋₊ = k := (Finset.mem_filter.mp hρ).2
        have hnat_lt : ⌊‖ρ.1‖⌋₊ < 2 ^ (k + 1) :=
          hk_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) ⌊‖ρ.1‖⌋₊
        have hnorm_lt : ‖ρ.1‖ ≤ (2 : ℝ) ^ (k + 1) := by
          have h1 : ‖ρ.1‖ < (⌊‖ρ.1‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (⌊‖ρ.1‖⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat_lt
          linarith
        have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have hball : ρ.1 ∈ closedBall (2 : ℂ) ((2 : ℝ) ^ (k + 2)) := by
          rw [mem_closedBall, dist_eq_norm]
          calc ‖ρ.1 - 2‖ ≤ ‖ρ.1‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
            _ = ‖ρ.1‖ + 2 := by rw [Complex.norm_ofNat]
            _ ≤ (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by linarith
            _ = (2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring
        exact ⟨hball, xi_eq_zero_of_mem ρ.2⟩
      have hcard_eq : uk.card = (uk.image Subtype.val).card :=
        (Finset.card_image_of_injective uk Subtype.val_injective).symm
      have hcard_bound : (uk.card : ℝ) ≤ (16 * ((k : ℝ) + 3) + C1) * (2 : ℝ) ^ k := by
        rw [hcard_eq]
        exact card_zeros_closedBall_dyadic k (uk.image Subtype.val) hsub_zeros
      have hk3 : ((k : ℝ) + 3) ≤ 6 * (3 / 2 : ℝ) ^ k := by
        have := nat_add_one_le_two_mul_three_halves_pow k
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hC1_pow : C1 ≤ C1 * (3 / 2 : ℝ) ^ k :=
        le_mul_of_one_le_right hC1_nonneg (one_le_pow₀ (by norm_num))
      calc ∑ ρ ∈ uk, ‖ρ.1‖⁻¹ ^ 2
          ≤ ∑ _ρ ∈ uk, (1 / 4 : ℝ) ^ k := Finset.sum_le_sum hterm
        _ = (uk.card : ℝ) * (1 / 4 : ℝ) ^ k := by simp
        _ ≤ ((16 * ((k : ℝ) + 3) + C1) * (2 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k := by
            gcongr
        _ = (16 * ((k : ℝ) + 3) + C1) * (1 / 2 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (96 * (3 / 2 : ℝ) ^ k + C1 * (3 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (96 + C1) * (3 / 4 : ℝ) ^ k := by
            rw [← add_mul, mul_assoc, ← mul_pow]
            norm_num
    calc ∑ k ∈ Finset.range K, ∑ ρ ∈ u_large.filter (fun ρ ↦ shell ρ = k), ‖ρ.1‖⁻¹ ^ 2
        ≤ ∑ k ∈ Finset.range K, (96 + C1) * (3 / 4 : ℝ) ^ k := Finset.sum_le_sum hshell_le
      _ ≤ ∑' k : ℕ, (96 + C1) * (3 / 4 : ℝ) ^ k :=
          hgeom_sum.sum_le_tsum (Finset.range K) (fun k _ ↦ by positivity)

end
