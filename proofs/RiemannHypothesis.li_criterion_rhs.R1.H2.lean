import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.NumberTheory.LSeries.ZetaZeros

/-!
# Proof of `RiemannHypothesis.li_criterion_rhs.R1.H2`

Proves `RiemannHypothesis.nontrivialPosZeros.Infinite` unconditionally via global
order-1 growth of `completedRiemannZeta₀`, zero extraction, Borel-Caratheodory,
Cauchy's second-derivative estimate, and the super-exponential lower bound on `ξ(2n)`.
-/

section

open Complex Real Set Filter MeasureTheory HurwitzZeta Metric Topology MeromorphicOn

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

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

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

/-- Global growth bound on `ξ`: for `R ≥ 4` and `‖z‖ ≤ R`, `‖ξ(z)‖ ≤ exp(2 R log R)`. -/
private lemma norm_xi_le_global {R : ℝ} (hR : 4 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖xi z‖ ≤ Real.exp (2 * R * Real.log R) := by
  have h1z_norm : ‖1 - z‖ ≤ R + 1 := by
    calc ‖1 - z‖ = ‖(1 : ℂ) + (-z)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖-z‖ := norm_add_le _ _
      _ = 1 + ‖z‖ := by rw [norm_one, norm_neg]
      _ ≤ R + 1 := by linarith
  set N : ℕ := Nat.ceil (R / 2)
  have hN_ge : R / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ R := by
    have hlt : (N : ℝ) < R / 2 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hre_abs : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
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
  have hpoly : 4 * R * (R + 1) + 1 ≤ R ^ 4 := by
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
  have hxi_le : ‖xi z‖ ≤ (4 * R * (R + 1) + 1) * Real.exp (R * Real.log R) := by
    unfold xi
    have hmul : ‖z * (1 - z) * completedRiemannZeta₀ z‖ ≤
        4 * R * (R + 1) * Real.exp (R * Real.log R) := by
      rw [norm_mul, norm_mul]
      have h12 : ‖z‖ * ‖1 - z‖ ≤ R * (R + 1) :=
        mul_le_mul hz h1z_norm (norm_nonneg _) (by linarith)
      have h3 : ‖completedRiemannZeta₀ z‖ ≤ 4 * Real.exp (R * Real.log R) := by linarith
      have := mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
      linarith
    calc ‖z * (1 - z) * completedRiemannZeta₀ z - 1‖
        ≤ ‖z * (1 - z) * completedRiemannZeta₀ z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 4 * R * (R + 1) * Real.exp (R * Real.log R) + 1 := by rw [norm_one]; linarith
      _ ≤ 4 * R * (R + 1) * Real.exp (R * Real.log R) + 1 * Real.exp (R * Real.log R) := by
          linarith
      _ = (4 * R * (R + 1) + 1) * Real.exp (R * Real.log R) := by ring
  calc ‖xi z‖ ≤ (4 * R * (R + 1) + 1) * Real.exp (R * Real.log R) := hxi_le
    _ ≤ R ^ 4 * Real.exp (R * Real.log R) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ ≤ Real.exp (R * Real.log R) * Real.exp (R * Real.log R) :=
        mul_le_mul_of_nonneg_right hR4 (Real.exp_nonneg _)
    _ = Real.exp (2 * R * Real.log R) := by rw [← Real.exp_add]; congr 1; ring

/-- Complex conjugate symmetry of `xi`. -/
private lemma mellin_g1_conj (z : ℂ) :
    mellin g1 (starRingEnd ℂ z) = starRingEnd ℂ (mellin g1 z) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htpos : (0 : ℝ) < t := ht
  have hg1 : starRingEnd ℂ (g1 t) = g1 t := by
    by_cases h1 : 1 < t
    · simp [g1, indicator_of_mem (mem_Ioi.mpr h1)]
    · simp [g1, indicator_of_notMem (show t ∉ Ioi 1 from h1)]
  have hcpow : starRingEnd ℂ ((t : ℂ) ^ (z - 1)) = (t : ℂ) ^ (starRingEnd ℂ z - 1) := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    rw [Complex.cpow_def_of_ne_zero ht0, Complex.cpow_def_of_ne_zero ht0, ← Complex.exp_conj]
    congr 1
    rw [map_mul, ← Complex.ofReal_log htpos.le, Complex.conj_ofReal, map_sub, map_one]
  simp only [smul_eq_mul, map_mul, hcpow, hg1]

private lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have h2c : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hΛ0 : completedRiemannZeta₀ (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta₀ s) := by
    rw [completedRiemannZeta₀_eq_mellin_g1, completedRiemannZeta₀_eq_mellin_g1]
    have h1 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by rw [map_div₀, h2c]
    have h2 : (1 - starRingEnd ℂ s) / 2 = starRingEnd ℂ ((1 - s) / 2) := by
      rw [map_div₀, map_sub, map_one, h2c]
    rw [h1, h2, mellin_g1_conj, mellin_g1_conj]
    rw [map_div₀, map_add, h2c]
  unfold xi
  rw [hΛ0]
  simp

/-- Tight bound `‖mellin g1 z‖ ≤ 1 / 6` for `z.re ≤ 1`. -/
private lemma norm_mellin_g1_le_one_sixth {z : ℂ} (hz : z.re ≤ 1) :
    ‖mellin g1 z‖ ≤ 1 / 6 := by
  have hderiv : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(4 / 3 : ℝ) * Real.exp (-3 * t)) (4 * Real.exp (-3 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) x := by
      simpa using (hasDerivAt_id x).const_mul (-3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-3 * t)) (Real.exp (-3 * x) * -3) x :=
      (Real.hasDerivAt_exp (-3 * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ ↦ -(4 / 3 : ℝ) * Real.exp (-3 * t))
        (-(4 / 3 : ℝ) * (Real.exp (-3 * x) * -3)) x :=
      h2.const_mul (-(4 / 3 : ℝ))
    have hder : -(4 / 3 : ℝ) * (Real.exp (-3 * x) * -3) = 4 * Real.exp (-3 * x) := by ring
    rwa [hder] at h3
  have hnonneg : ∀ x ∈ Ioi (1 : ℝ), 0 ≤ 4 * Real.exp (-3 * x) := fun _ _ ↦ by positivity
  have htend : Tendsto (fun t : ℝ ↦ -(4 / 3 : ℝ) * Real.exp (-3 * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -3 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-(4 / 3 : ℝ))
  have hint : IntegrableOn (fun x : ℝ ↦ 4 * Real.exp (-3 * x)) (Ioi 1) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hval : ∫ x in Ioi (1 : ℝ), 4 * Real.exp (-3 * x) = (4 / 3 : ℝ) * Real.exp (-3) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    ring
  have hmeq : mellin g1 z =
      ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (z - 1) • ((evenKernel 0 x - 1 : ℝ) : ℂ) := by
    unfold mellin g1
    have hfun : (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) •
        Set.indicator (Ioi 1) (fun t ↦ ((evenKernel 0 t - 1 : ℝ) : ℂ)) x) =
        Set.indicator (Ioi 1) (fun x : ℝ ↦ (x : ℂ) ^ (z - 1) • ((evenKernel 0 x - 1 : ℝ) : ℂ)) := by
      ext x
      by_cases hx : x ∈ Ioi (1 : ℝ) <;> simp [hx]
    rw [hfun, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  rw [hmeq]
  have hle : ‖∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (z - 1) • ((evenKernel 0 x - 1 : ℝ) : ℂ)‖ ≤
      ∫ x in Ioi (1 : ℝ), 4 * Real.exp (-3 * x) := by
    refine MeasureTheory.norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have hb := evenKernel_zero_sub_one_bounds hx1.le
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hb.1]
    have hxp : x ^ (z.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
    have hexp : Real.exp (-Real.pi * x) ≤ Real.exp (-3 * x) := by
      apply Real.exp_le_exp.mpr
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have h1 : x ^ (z.re - 1) * (evenKernel 0 x - 1) ≤ 1 * (4 * Real.exp (-3 * x)) :=
      mul_le_mul hxp (hb.2.trans (by linarith)) hb.1 zero_le_one
    linarith
  rw [hval] at hle
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    exact h3
  have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp3
  linarith

private lemma xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp [xi]
  · have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_re] at hs
      linarith
    rw [xi_eq_mul_completedRiemannZeta hs0 hs1]
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
    have hΛ : completedRiemannZeta s ≠ 0 := by
      intro h
      rw [riemannZeta_def_of_ne_zero hs0, h, zero_div] at hζ
      exact hζ rfl
    exact mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1.symm)) hΛ

private lemma xi_ne_zero_of_re_le_zero {s : ℂ} (hs : s.re ≤ 0) : xi s ≠ 0 := by
  rw [← xi_one_sub]
  apply xi_ne_zero_of_one_le_re
  simp only [sub_re, one_re]
  linarith

private lemma xi_ne_zero_of_real_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : xi (x : ℂ) ≠ 0 := by
  have hΛ : ‖completedRiemannZeta₀ (x : ℂ)‖ ≤ 1 / 6 := by
    rw [completedRiemannZeta₀_eq_mellin_g1]
    have hb1 : ‖mellin g1 ((x : ℂ) / 2)‖ ≤ 1 / 6 :=
      norm_mellin_g1_le_one_sixth (by simp; linarith)
    have hb2 : ‖mellin g1 ((1 - (x : ℂ)) / 2)‖ ≤ 1 / 6 :=
      norm_mellin_g1_le_one_sixth (by simp; linarith)
    calc ‖(mellin g1 ((x : ℂ) / 2) + mellin g1 ((1 - (x : ℂ)) / 2)) / 2‖
        = ‖mellin g1 ((x : ℂ) / 2) + mellin g1 ((1 - (x : ℂ)) / 2)‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖mellin g1 ((x : ℂ) / 2)‖ + ‖mellin g1 ((1 - (x : ℂ)) / 2)‖) / 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ 1 / 6 := by linarith
  have hprod : ‖(x : ℂ) * (1 - (x : ℂ)) * completedRiemannZeta₀ (x : ℂ)‖ < 1 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have h1x : ‖(1 : ℂ) - (x : ℂ)‖ = 1 - x := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [h1x]
    have hxx : x * (1 - x) ≤ 1 := by nlinarith
    have h1 : x * (1 - x) * ‖completedRiemannZeta₀ (x : ℂ)‖ ≤ 1 * (1 / 6) :=
      mul_le_mul hxx hΛ (norm_nonneg _) zero_le_one
    linarith
  intro h0
  have heq : (x : ℂ) * (1 - (x : ℂ)) * completedRiemannZeta₀ (x : ℂ) = 1 :=
    sub_eq_zero.mp h0
  rw [heq, norm_one] at hprod
  exact lt_irrefl 1 hprod

private lemma xi_zero_mem_or_conj {z : ℂ} (hz : xi z = 0) :
    z ∈ RiemannHypothesis.nontrivialPosZeros ∨
      starRingEnd ℂ z ∈ RiemannHypothesis.nontrivialPosZeros := by
  have hre0 : 0 < z.re := by
    by_contra h
    exact xi_ne_zero_of_re_le_zero (not_lt.mp h) hz
  have hre1 : z.re < 1 := by
    by_contra h
    exact xi_ne_zero_of_one_le_re (not_lt.mp h) hz
  have him : z.im ≠ 0 := by
    intro him0
    have hreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hreal] at hz
    exact xi_ne_zero_of_real_Ioo hre0 hre1 hz
  have hzeta_of_xi : ∀ w : ℂ, 0 < w.re → w.re < 1 → xi w = 0 → riemannZeta w = 0 := by
    intro w hw0 hw1 hxiw
    have hw_ne0 : w ≠ 0 := by intro h; rw [h, zero_re] at hw0; linarith
    have hw_ne1 : w ≠ 1 := by intro h; rw [h, one_re] at hw1; linarith
    rw [xi_eq_mul_completedRiemannZeta hw_ne0 hw_ne1] at hxiw
    have hΛw : completedRiemannZeta w = 0 := by
      rcases mul_eq_zero.mp hxiw with h | h
      · exfalso
        rcases mul_eq_zero.mp h with h0 | h1
        · exact hw_ne0 h0
        · exact hw_ne1 (sub_eq_zero.mp h1).symm
      · exact h
    rw [riemannZeta_def_of_ne_zero hw_ne0, hΛw, zero_div]
  rcases lt_or_gt_of_ne him with hlt | hgt
  · right
    have hw_xi : xi (starRingEnd ℂ z) = 0 := by rw [xi_conj, hz, map_zero]
    refine ⟨by simpa using hre0, by simpa using hre1, by simpa using hlt, ?_⟩
    exact hzeta_of_xi _ (by simpa using hre0) (by simpa using hre1) hw_xi
  · left
    exact ⟨hre0, hre1, hgt, hzeta_of_xi z hre0 hre1 hz⟩

/-- Any continuous logarithm of a nowhere-vanishing entire function is entire. -/
private lemma differentiable_of_continuous_exp_eq {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg_ne : ∀ z, g z ≠ 0) (hh_cont : Continuous h) (h_exp : ∀ z, Complex.exp (h z) = g z) :
    Differentiable ℂ h := by
  intro z₀
  have hlog_at : DifferentiableAt ℂ (fun z ↦ Complex.log (g z / g z₀) + h z₀) z₀ := by
    have hdiv : DifferentiableAt ℂ (fun z ↦ g z / g z₀) z₀ := (hg z₀).div_const (g z₀)
    have h1 : g z₀ / g z₀ = 1 := div_self (hg_ne z₀)
    have hslit : g z₀ / g z₀ ∈ slitPlane := by rw [h1]; exact one_mem_slitPlane
    exact ((Complex.differentiableAt_log hslit).comp z₀ hdiv).add (differentiableAt_const _)
  have hev : (fun z ↦ Complex.log (g z / g z₀) + h z₀) =ᶠ[𝓝 z₀] h := by
    have hcont_sub : ContinuousAt (fun z ↦ h z - h z₀) z₀ :=
      hh_cont.continuousAt.sub continuousAt_const
    have hball : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (h z₀ - h z₀) := by
      rw [sub_self]
      exact Metric.ball_mem_nhds 0 Real.pi_pos
    filter_upwards [hcont_sub.preimage_mem_nhds hball] with z hz
    have hnorm : ‖h z - h z₀‖ < Real.pi := by simpa [mem_ball, dist_eq_norm] using hz
    have him_abs : |(h z - h z₀).im| < Real.pi :=
      (Complex.abs_im_le_norm _).trans_lt hnorm
    have hexp_div : Complex.exp (h z - h z₀) = g z / g z₀ := by
      rw [Complex.exp_sub, h_exp z, h_exp z₀]
    rw [← hexp_div, Complex.log_exp (abs_lt.mp him_abs).1 (abs_lt.mp him_abs).2.le]
    ring
  exact hlog_at.congr_of_eventuallyEq hev.symm

/-- Elementary lower bound on factorials: `k ^ m ≤ (k + m)!`. -/
private lemma pow_le_factorial_add (k m : ℕ) : k ^ m ≤ (k + m).factorial := by
  induction m with
  | zero =>
    simp only [pow_zero, add_zero]
    exact Nat.factorial_pos k
  | succ m ih =>
    rw [pow_succ, Nat.add_succ, Nat.factorial_succ]
    calc k ^ m * k ≤ (k + m).factorial * (k + m + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = (k + m + 1) * (k + m).factorial := mul_comm _ _

/-- Lower bound `((n - 1)! : ℝ) / π ^ n ≤ ‖ξ(2n)‖` for every `n ≥ 1`. -/
private lemma factorial_div_pi_pow_le_norm_xi {n : ℕ} (hn : 1 ≤ n) :
    (((n - 1).factorial : ℝ)) / Real.pi ^ n ≤ ‖xi (2 * n : ℂ)‖ := by
  have hs0 : (2 * n : ℂ) ≠ 0 := by
    have : (2 * n : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hs1 : (2 * n : ℂ) ≠ 1 := by
    have : (2 * n : ℕ) ≠ 1 := by omega
    exact_mod_cast this
  have hre : 1 < (2 * n : ℂ).re := by
    have h1 : (2 : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (show 2 ≤ 2 * n by omega)
    have h2 : ((2 * n : ℂ)).re = (2 * n : ℝ) := by norm_cast
    push_cast at h1
    linarith
  rw [xi_eq_mul_completedRiemannZeta hs0 hs1, completedZeta_eq_tsum_of_one_lt_re hre]
  have hhalf : (2 * n : ℂ) / 2 = (n : ℂ) := by ring
  have hneghalf : -(2 * n : ℂ) / 2 = -(n : ℂ) := by ring
  rw [hhalf, hneghalf]
  have hgam : Complex.Gamma (n : ℂ) = (((n - 1).factorial : ℕ) : ℂ) := by
    have hn1 : (n : ℂ) = ((n - 1 : ℕ) : ℂ) + 1 := by
      have : n = n - 1 + 1 := by omega
      exact_mod_cast this
    rw [hn1, Complex.Gamma_nat_eq_factorial]
  have htsum_real : (∑' k : ℕ, 1 / (k : ℂ) ^ (2 * n : ℂ)) =
      ((∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1 with k
    have hk : (k : ℂ) ^ (2 * n : ℂ) = (k : ℂ) ^ (2 * n : ℕ) := by
      have : (2 * n : ℂ) = ((2 * n : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.cpow_natCast]
    rw [hk]
    push_cast
    rfl
  have htsum_ge1 : (1 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ) := by
    have hsumm : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * n : ℕ)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * n)
    have hle := hsumm.le_tsum 1 (fun k _ ↦ by positivity)
    simpa using hle
  have hpi_norm : ‖(Real.pi : ℂ) ^ (-(n : ℂ))‖ = (Real.pi ^ n)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp only [neg_re, natCast_re, Real.rpow_neg Real.pi_pos.le, Real.rpow_natCast]
  have hpref : (1 : ℝ) ≤ ‖(2 * n : ℂ) * (1 - 2 * n : ℂ)‖ := by
    rw [norm_mul]
    have h2n : ‖(2 * n : ℂ)‖ = (2 * n : ℝ) := by
      rw [show (2 * n : ℂ) = ((2 * n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h12n : ‖(1 : ℂ) - 2 * n‖ = (2 * n : ℝ) - 1 := by
      rw [show (1 : ℂ) - 2 * n = (-(2 * (n : ℝ) - 1) : ℝ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)]
    rw [h2n, h12n]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [hgam, htsum_real]
  have hnorm_rhs :
      ‖(2 * (n : ℂ)) * (1 - 2 * (n : ℂ)) *
          ((Real.pi : ℂ) ^ (-(n : ℂ)) * (((n - 1).factorial : ℕ) : ℂ) *
            ((∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ) : ℝ) : ℂ))‖ =
      ‖(2 * (n : ℂ)) * (1 - 2 * (n : ℂ))‖ *
          ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ) *
            (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ))) := by
    simp only [norm_mul, hpi_norm, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ))]
  rw [hnorm_rhs, div_eq_inv_mul]
  have h1 : (Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ) * 1 ≤
      (Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ)) :=
    mul_le_mul_of_nonneg_left htsum_ge1 (by positivity)
  have h2 : 1 * ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ)) ≤
      ‖(2 * n : ℂ) * (1 - 2 * n : ℂ)‖ *
        ((Real.pi ^ n)⁻¹ * ((n - 1).factorial : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n : ℕ))) := by
    refine mul_le_mul hpref (by linarith) (by positivity) (norm_nonneg _)
  linarith

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1.H2 := by
  classical
  intro hfin
  -- Step 1: Under the assumption `hfin`, `xi` has only finitely many zeros in all of `ℂ`.
  have hzeros_fin : {z : ℂ | xi z = 0}.Finite := by
    refine (hfin.union (hfin.image (starRingEnd ℂ))).subset ?_
    intro z hz
    rcases xi_zero_mem_or_conj hz with h | h
    · exact Or.inl h
    · refine Or.inr ⟨starRingEnd ℂ z, h, ?_⟩
      simp
  -- Step 2: Factor out all zeros of `xi` via `MeromorphicOn.extract_zeros_poles`.
  set D := MeromorphicOn.divisor xi (univ : Set ℂ)
  have hD_supp : D.support.Finite := by
    refine hzeros_fin.subset ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hne
    have h0 : D z = 0 := by
      dsimp only [D]
      rw [AnalyticOnNhd.divisor_apply (xi_analyticOnNhd univ) (mem_univ z),
        (xi_analyticOnNhd univ z (mem_univ z)).analyticOrderAt_eq_zero.mpr hne]
      simp
    exact hz h0
  have hne_top : ∀ u : (univ : Set ℂ), meromorphicOrderAt xi u ≠ ⊤ := by
    intro ⟨u, _⟩
    rw [(xi_analyticOnNhd univ u (mem_univ u)).meromorphicOrderAt_eq]
    have h2 : analyticOrderAt xi 2 ≠ ⊤ := by
      rw [(xi_analyticOnNhd univ 2 (mem_univ _)).analyticOrderAt_eq_zero.mpr xi_two_ne_zero]
      exact ENat.zero_ne_top
    have hu : analyticOrderAt xi u ≠ ⊤ :=
      (xi_analyticOnNhd univ).analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
        (mem_univ 2) (mem_univ u) h2
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hu
    rw [← hm]
    simp
  obtain ⟨g, hg_an, hg_ne_sub, hEq⟩ :=
    (xi_analyticOnNhd univ).meromorphicOn.extract_zeros_poles hne_top hD_supp
  have hg_diff : Differentiable ℂ g := fun z ↦ (hg_an z (mem_univ z)).differentiableAt
  have hg_ne : ∀ z : ℂ, g z ≠ 0 := fun z ↦ hg_ne_sub ⟨z, mem_univ z⟩
  set S : Finset ℂ := hD_supp.toFinset
  let P : ℂ → ℂ := fun z ↦ ∏ u ∈ S, (z - u) ^ (D u).toNat
  have hP_cont : Continuous P := by
    refine continuous_finsetProd S fun u _ ↦ ?_
    exact (continuous_id.sub continuous_const).pow _
  have hxi_eq : ∀ z : ℂ, xi z = P z * g z := by
    have hfac_eq : ∀ z : ℂ, (∏ᶠ u, (fun x : ℂ ↦ x - u) ^ D u) z = P z := by
      intro z
      have hms : (Function.mulSupport fun u : ℂ ↦ (fun x : ℂ ↦ x - u) ^ D u) ⊆ (S : Set ℂ) := by
        intro u hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
        intro hDu
        rw [Function.mem_mulSupport] at hu
        apply hu
        ext x
        simp [hDu]
      rw [finprod_eq_prod_of_mulSupport_subset _ hms, Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      change (z - u) ^ D u = (z - u) ^ (D u).toNat
      have hnn : 0 ≤ D u := AnalyticOnNhd.divisor_nonneg (xi_analyticOnNhd univ) u
      conv_lhs => rw [← Int.toNat_of_nonneg hnn]
      rw [zpow_natCast]
    have hcodis : xi =ᶠ[Filter.codiscreteWithin univ] fun z ↦ P z * g z := by
      filter_upwards [hEq] with z hz
      change xi z = (∏ᶠ u, (fun x : ℂ ↦ x - u) ^ D u) z * g z at hz
      rw [hfac_eq z] at hz
      exact hz
    intro z
    have hnhds : xi =ᶠ[𝓝[≠] z] fun w ↦ P w * g w := by
      change {w | xi w = P w * g w} ∈ 𝓝[≠] z
      have hmem := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hcodis) z (mem_univ z)
      simpa only [compl_univ, union_empty] using hmem
    exact tendsto_nhds_unique
      (xi_differentiable.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hP_cont.mul hg_diff.continuous).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' hnhds.symm)
  -- Step 3: Growth bound on `g`.
  set R0 : ℝ := 1 + (S.sup fun u ↦ Nat.ceil ‖u‖ : ℕ)
  have hR0_pos : 0 < R0 := by positivity
  have hP_ge1 : ∀ {z : ℂ}, R0 ≤ ‖z‖ → 1 ≤ ‖P z‖ := by
    intro z hz
    dsimp only [P]
    rw [norm_prod]
    refine Finset.one_le_prod fun u hu ↦ ?_
    rw [norm_pow]
    refine one_le_pow₀ ?_
    have hu_le : ‖u‖ ≤ (S.sup fun v ↦ Nat.ceil ‖v‖ : ℕ) := by
      have h1 : ‖u‖ ≤ (Nat.ceil ‖u‖ : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil ‖u‖ ≤ S.sup fun v ↦ Nat.ceil ‖v‖ :=
        Finset.le_sup (f := fun v ↦ Nat.ceil ‖v‖) hu
      exact h1.trans (by exact_mod_cast h2)
    have htri : ‖z‖ - ‖u‖ ≤ ‖z - u‖ := norm_sub_norm_le z u
    linarith
  obtain ⟨M0_raw, hM0_raw⟩ :=
    (isCompact_closedBall (0 : ℂ) R0).exists_bound_of_continuousOn hg_diff.continuous.continuousOn
  set M0 : ℝ := max 1 M0_raw
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hg_bound : ∀ {R : ℝ}, 4 ≤ R → ∀ {z : ℂ}, ‖z‖ ≤ R →
      ‖g z‖ ≤ M0 * Real.exp (2 * R * Real.log R) := by
    intro R hR z hz
    have hexp_ge1 : 1 ≤ Real.exp (2 * R * Real.log R) :=
      Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    by_cases hbig : R0 ≤ ‖z‖
    · have hPz : 1 ≤ ‖P z‖ := hP_ge1 hbig
      have hgz_le_xi : ‖g z‖ ≤ ‖xi z‖ := by
        have h1 : ‖xi z‖ = ‖P z‖ * ‖g z‖ := by rw [hxi_eq z, norm_mul]
        nlinarith [norm_nonneg (g z)]
      calc ‖g z‖ ≤ ‖xi z‖ := hgz_le_xi
        _ ≤ Real.exp (2 * R * Real.log R) := norm_xi_le_global hR hz
        _ ≤ M0 * Real.exp (2 * R * Real.log R) := le_mul_of_one_le_left (by positivity) hM0_ge1
    · have hsmall : z ∈ closedBall (0 : ℂ) R0 := by
        rw [mem_closedBall, dist_zero_right]
        linarith
      have hgz : ‖g z‖ ≤ M0 := (hM0_raw z hsmall).trans (le_max_right _ _)
      exact hgz.trans (le_mul_of_one_le_right (by linarith) hexp_ge1)
  -- Step 4: Global holomorphic logarithm `g = exp ∘ h`.
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace ⟨0, mem_univ 0⟩
    exact SimplyConnectedSpace.ofContractible _
  have hnot0 : (0 : ℂ) ∉ g '' univ := by
    rintro ⟨z, _, hz0⟩
    exact hg_ne z hz0
  obtain ⟨h, hh_contOn, h_expOn⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hg_diff.continuous.continuousOn hnot0
  have hh_cont : Continuous h := continuousOn_univ.mp hh_contOn
  have h_exp : ∀ z : ℂ, Complex.exp (h z) = g z := fun z ↦ h_expOn (mem_univ z)
  have hh_diff : Differentiable ℂ h := differentiable_of_continuous_exp_eq hg_diff hg_ne hh_cont h_exp
  -- Step 5: Borel-Caratheodory + Cauchy estimate => `h'' ≡ 0` => `h` is affine.
  have hre_bound : ∀ {R : ℝ}, 4 ≤ R → ∀ z ∈ ball (0 : ℂ) R,
      (h z).re ≤ Real.log M0 + 2 * R * Real.log R + 1 := by
    intro R hR z hz
    have hzn : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr (hg_ne z)
    have hre_eq : (h z).re = Real.log ‖g z‖ := by
      rw [← h_exp z, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    have hle := hg_bound hR hzn
    have hlog := Real.log_le_log hgz_pos hle
    rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp] at hlog
    linarith
  have hnorm_h_bound : ∀ {R : ℝ}, 4 ≤ R → ∀ {z : ℂ}, ‖z‖ ≤ 2 * R →
      ‖h z‖ ≤ 2 * (Real.log M0 + 8 * R * Real.log (4 * R) + 1) + 3 * ‖h 0‖ := by
    intro R hR z hz
    set M : ℝ := Real.log M0 + 2 * (4 * R) * Real.log (4 * R) + 1
    have hM_pos : 0 < M := by
      dsimp only [M]
      have h1 : 0 ≤ Real.log M0 := Real.log_nonneg hM0_ge1
      have h2 : 0 ≤ Real.log (4 * R) := Real.log_nonneg (by linarith)
      nlinarith
    have hz_ball : z ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff]
      linarith
    have hbc := Complex.borelCaratheodory hM_pos hh_diff.differentiableOn
      (fun w hw ↦ hre_bound (by linarith) w hw) (by linarith) hz_ball
    have hden_ge : 2 * R ≤ 4 * R - ‖z‖ := by linarith
    have hden_pos : 0 < 4 * R - ‖z‖ := by linarith
    have hterm1 : 2 * M * ‖z‖ / (4 * R - ‖z‖) ≤ 2 * M := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have hterm2 : ‖h 0‖ * (4 * R + ‖z‖) / (4 * R - ‖z‖) ≤ 3 * ‖h 0‖ := by
      rw [div_le_iff₀ hden_pos]
      have h0nn : 0 ≤ ‖h 0‖ := norm_nonneg _
      nlinarith
    have hMeq : M = Real.log M0 + 8 * R * Real.log (4 * R) + 1 := by
      dsimp only [M]; ring
    linarith
  have hderiv2_zero : ∀ c : ℂ, deriv (deriv h) c = 0 := by
    intro c
    have hiter : iteratedDeriv 2 h c = deriv (deriv h) c := by
      simp [iteratedDeriv_succ]
    rw [← hiter]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    set B0 : ℝ := 4 * (Real.log M0 + 1) + 6 * ‖h 0‖ + 128
    have hB0_pos : 0 < B0 := by
      have : 0 ≤ Real.log M0 := Real.log_nonneg hM0_ge1
      have : 0 ≤ ‖h 0‖ := norm_nonneg _
      dsimp only [B0]; linarith
    set s : ℝ := max (max 4 (‖c‖ + 1)) (B0 / ε + 1)
    have hs_ge4 : 4 ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
    have hs_c : ‖c‖ + 1 ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
    have hs_eps : B0 / ε < s := by
      have : B0 / ε + 1 ≤ s := le_max_right _ _
      linarith
    set R : ℝ := s ^ 2
    have hR_ge4 : 4 ≤ R := by dsimp only [R]; nlinarith
    have hR_pos : 0 < R := by linarith
    have hs_pos : 0 < s := by linarith
    have hR_c : ‖c‖ ≤ R := by
      have : s ≤ s ^ 2 := by nlinarith
      linarith
    have hlog4R : Real.log (4 * R) ≤ 4 * s := by
      have hsq : 4 * R = (2 * s) ^ 2 := by dsimp only [R]; ring
      rw [hsq, Real.log_pow]
      have h1 : Real.log (2 * s) ≤ 2 * s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      push_cast
      linarith
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR_pos
      hh_diff.diffContOnCl (C := 2 * (Real.log M0 + 8 * R * Real.log (4 * R) + 1) + 3 * ‖h 0‖)
      (fun z hz ↦ by
        have hzc : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
        have hz2R : ‖z‖ ≤ 2 * R := by
          calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
            _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
            _ = R + ‖c‖ := by rw [hzc]
            _ ≤ 2 * R := by linarith
        exact hnorm_h_bound hR_ge4 hz2R)
    have hnum : (2 : ℕ).factorial * (2 * (Real.log M0 + 8 * R * Real.log (4 * R) + 1) + 3 * ‖h 0‖) ≤
        B0 * (R * s) := by
      have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [hfac2]
      have hlogM0 : 0 ≤ Real.log M0 := Real.log_nonneg hM0_ge1
      have h0nn : 0 ≤ ‖h 0‖ := norm_nonneg _
      have hRs_ge1 : 1 ≤ R * s := by dsimp only [R]; nlinarith
      have h1 : 4 * (Real.log M0 + 1) + 6 * ‖h 0‖ ≤ (4 * (Real.log M0 + 1) + 6 * ‖h 0‖) * (R * s) :=
        le_mul_of_one_le_right (by linarith) hRs_ge1
      have h2 : 32 * R * Real.log (4 * R) ≤ 128 * (R * s) := by nlinarith
      dsimp only [B0]
      linarith
    have hdiv_le : B0 * (R * s) / R ^ 2 ≤ ε := by
      have hsimp : B0 * (R * s) / R ^ 2 = B0 / s := by
        dsimp only [R]
        field_simp [hs_pos.ne']
      rw [hsimp, div_le_iff₀ hs_pos]
      have : B0 < ε * s := by rwa [div_lt_iff₀ hε, mul_comm] at hs_eps
      linarith
    calc ‖iteratedDeriv 2 h c‖
        ≤ (2 : ℕ).factorial * (2 * (Real.log M0 + 8 * R * Real.log (4 * R) + 1) + 3 * ‖h 0‖) / R ^ 2 :=
          hcauchy
      _ ≤ B0 * (R * s) / R ^ 2 := by gcongr
      _ ≤ ε := hdiv_le
  -- From `deriv (deriv h) ≡ 0`, deduce `h z = a * z + b`.
  set a : ℂ := deriv h 0
  set b : ℂ := h 0
  have hderiv_const : ∀ z : ℂ, deriv h z = a := by
    have hd_diff : Differentiable ℂ (deriv h) := hh_diff.deriv
    intro z
    exact is_const_of_deriv_eq_zero hd_diff hderiv2_zero z 0
  have hh_affine : ∀ z : ℂ, h z = a * z + b := by
    let q : ℂ → ℂ := fun z ↦ h z - a * z
    have hq_diff : Differentiable ℂ q := hh_diff.sub (differentiable_id.const_mul a)
    have hq_deriv : ∀ z : ℂ, deriv q z = 0 := by
      intro z
      have h1 : HasDerivAt q (deriv h z - a) z := by
        have ha : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
          simpa using (hasDerivAt_id z).const_mul a
        exact (hh_diff z).hasDerivAt.sub ha
      rw [h1.deriv, hderiv_const z, sub_self]
    intro z
    have hqz : q z = q 0 := is_const_of_deriv_eq_zero hq_diff hq_deriv z 0
    dsimp only [q, b] at hqz
    linear_combination hqz
  -- Step 6: Upper bound `‖xi (2n)‖ ≤ A ^ n` vs lower bound `(n - 1)! / π ^ n ≤ ‖xi (2n)‖`.
  set d : ℕ := ∑ u ∈ S, (D u).toNat
  set A : ℝ := max 1 ((2 + R0) ^ d * Real.exp (d + 2 * ‖a‖ + ‖b‖))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hupper : ∀ n : ℕ, 1 ≤ n → ‖xi (2 * n : ℂ)‖ ≤ A ^ n := by
    intro n hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hP_ub : ‖P (2 * n : ℂ)‖ ≤ ((2 + R0) * Real.exp (n : ℝ)) ^ d := by
      dsimp only [P]
      rw [norm_prod]
      have hterm : ∀ u ∈ S, ‖((2 * n : ℂ) - u) ^ (D u).toNat‖ ≤
          ((2 + R0) * Real.exp (n : ℝ)) ^ (D u).toNat := by
        intro u hu
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        have hu_le : ‖u‖ ≤ R0 := by
          have h1 : ‖u‖ ≤ (Nat.ceil ‖u‖ : ℝ) := Nat.le_ceil _
          have h2 : Nat.ceil ‖u‖ ≤ S.sup fun v ↦ Nat.ceil ‖v‖ :=
            Finset.le_sup (f := fun v ↦ Nat.ceil ‖v‖) hu
          have h3 : (Nat.ceil ‖u‖ : ℝ) ≤ (S.sup fun v ↦ Nat.ceil ‖v‖ : ℕ) := by exact_mod_cast h2
          dsimp only [R0]
          linarith
        have h2n : ‖(2 * n : ℂ)‖ = 2 * (n : ℝ) := by
          rw [show (2 * n : ℂ) = ((2 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn_exp : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc ‖(2 * n : ℂ) - u‖ ≤ ‖(2 * n : ℂ)‖ + ‖u‖ := norm_sub_le _ _
          _ = 2 * (n : ℝ) + ‖u‖ := by rw [h2n]
          _ ≤ 2 * (n : ℝ) + R0 * (n : ℝ) := by nlinarith
          _ = (2 + R0) * (n : ℝ) := by ring
          _ ≤ (2 + R0) * Real.exp (n : ℝ) := by gcongr
      calc ∏ u ∈ S, ‖((2 * n : ℂ) - u) ^ (D u).toNat‖
          ≤ ∏ u ∈ S, ((2 + R0) * Real.exp (n : ℝ)) ^ (D u).toNat :=
            Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) hterm
        _ = ((2 + R0) * Real.exp (n : ℝ)) ^ (∑ u ∈ S, (D u).toNat) := by
            rw [Finset.prod_pow_eq_pow_sum]
    have hg_ub : ‖g (2 * n : ℂ)‖ ≤ Real.exp ((2 * ‖a‖ + ‖b‖) * (n : ℝ)) := by
      rw [← h_exp, hh_affine, Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre_le : (a * (2 * n : ℂ) + b).re ≤ ‖a * (2 * n : ℂ) + b‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      have h2n : ‖(2 * n : ℂ)‖ = 2 * (n : ℝ) := by
        rw [show (2 * n : ℂ) = ((2 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖a * (2 * n : ℂ) + b‖ ≤ 2 * ‖a‖ * (n : ℝ) + ‖b‖ := by
        calc ‖a * (2 * n : ℂ) + b‖ ≤ ‖a * (2 * n : ℂ)‖ + ‖b‖ := norm_add_le _ _
          _ = ‖a‖ * (2 * (n : ℝ)) + ‖b‖ := by rw [norm_mul, h2n]
          _ = 2 * ‖a‖ * (n : ℝ) + ‖b‖ := by ring
      have hb_le : ‖b‖ ≤ ‖b‖ * (n : ℝ) := le_mul_of_one_le_right (norm_nonneg _) hn_ge1
      linarith
    rw [hxi_eq, norm_mul]
    have hprod_le : ‖P (2 * n : ℂ)‖ * ‖g (2 * n : ℂ)‖ ≤
        ((2 + R0) ^ d * Real.exp (d + 2 * ‖a‖ + ‖b‖)) ^ n := by
      have hmul := mul_le_mul hP_ub hg_ub (norm_nonneg _) (by positivity)
      have hrhs_eq : ((2 + R0) * Real.exp (n : ℝ)) ^ d * Real.exp ((2 * ‖a‖ + ‖b‖) * (n : ℝ)) =
          (2 + R0) ^ d * Real.exp (((d : ℝ) + 2 * ‖a‖ + ‖b‖) * (n : ℝ)) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hpow_ge : (2 + R0) ^ d ≤ ((2 + R0) ^ d) ^ n := by
        have hbase : 1 ≤ (2 + R0) ^ d := one_le_pow₀ (by linarith)
        have : ((2 + R0) ^ d) ^ (1 : ℕ) ≤ ((2 + R0) ^ d) ^ n :=
          pow_le_pow_right₀ hbase hn
        simpa using this
      have hexp_pow : Real.exp (((d : ℝ) + 2 * ‖a‖ + ‖b‖) * (n : ℝ)) =
          (Real.exp ((d : ℝ) + 2 * ‖a‖ + ‖b‖)) ^ n := by
        rw [← Real.exp_nat_mul, mul_comm]
      rw [hrhs_eq, hexp_pow] at hmul
      rw [mul_pow]
      exact hmul.trans (mul_le_mul_of_nonneg_right hpow_ge (by positivity))
    exact hprod_le.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
  -- Step 7: Elementary contradiction at `n = 2 * M^2 + 3`.
  set M : ℕ := max 2 (Nat.ceil (Real.pi * A))
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hpiA_le : Real.pi * A ≤ (M : ℝ) := by
    have h1 : Real.pi * A ≤ (Nat.ceil (Real.pi * A) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.pi * A) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 _
    exact h1.trans h2
  set k : ℕ := M ^ 2
  set m : ℕ := M ^ 2 + 2
  set n : ℕ := k + m + 1
  have hn_ge1 : 1 ≤ n := by omega
  have hlow := factorial_div_pi_pow_le_norm_xi hn_ge1
  have hup := hupper n hn_ge1
  have hcomb : ((n - 1).factorial : ℝ) ≤ (M : ℝ) ^ n := by
    have h1 : ((n - 1).factorial : ℝ) ≤ (Real.pi * A) ^ n := by
      have hpi_pos : 0 < Real.pi ^ n := pow_pos Real.pi_pos n
      rw [div_le_iff₀ hpi_pos] at hlow
      have h2 : ((n - 1).factorial : ℝ) ≤ A ^ n * Real.pi ^ n := by
        nlinarith [hlow, hup]
      rw [mul_pow, mul_comm (Real.pi ^ n)]
      exact h2
    exact h1.trans (pow_le_pow_left₀ (by positivity) hpiA_le n)
  have hnat_gt : M ^ n < (n - 1).factorial := by
    have hkm : k ^ m ≤ (k + m).factorial := pow_le_factorial_add k m
    have hkm_eq : k ^ m = M ^ (n + 1) := by
      dsimp only [k, m, n]
      rw [← pow_mul]
      congr 1
      ring
    have hsub : n - 1 = k + m := by omega
    rw [hsub]
    calc M ^ n < M ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
      _ = k ^ m := hkm_eq.symm
      _ ≤ (k + m).factorial := hkm
  have hreal_gt : (M : ℝ) ^ n < ((n - 1).factorial : ℝ) := by exact_mod_cast hnat_gt
  linarith

end
