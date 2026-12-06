import OMAStatements.S_arxiv_2111_02731

/-!
For sample size three at index one half, any positive mixture of the
negative-binomial compound Poisson model makes a rescaled Hankel quadratic
form nonnegative. For the Poisson–Kingman law conditional on a given total
mass, dominated convergence as the mass grows gives a limiting quadratic
form of value `1 / 3 - π / 8` in one direction. This is negative, so a
conditional law with a finite positive total mass violates the conjecture.
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped BigOperators Topology
open OMA.S_arxiv_2111_02731


noncomputable section


private theorem hermite_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (fun j : ℕ => hermite m (1 / ((j : ℝ) + 1))) atTop (𝓝 (hermite m 0)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let g := fun x : ℝ => exp (-x) * x ^ ((m : ℝ) / 2 - 1)
  have hg : Integrable g μ :=
    Real.GammaIntegral_convergent (s := (m : ℝ) / 2) (by exact div_pos (by exact_mod_cast hm) (by norm_num))
  have hz : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h :
      Tendsto (fun j : ℕ => ∫ x, g x * exp (-((1 / ((j : ℝ) + 1)) * sqrt (2 * x))) ∂μ)
        atTop (𝓝 (∫ x, g x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro j
      apply hg.aestronglyMeasurable.mul
      fun_prop
    · exact hg
    · intro j
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have harg : 0 ≤ (1 / ((j : ℝ) + 1)) * sqrt (2 * x) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; positivity)]
      have hle : exp (-((1 / ((j : ℝ) + 1)) * sqrt (2 * x))) ≤ 1 := by
        simpa only [exp_zero] using exp_le_exp.mpr (neg_nonpos.mpr harg)
      exact mul_le_of_le_one_right (by dsimp [g]; positivity) hle
    · apply ae_of_all
      intro x
      have hExp : Tendsto (fun j : ℕ => exp (-((1 / ((j : ℝ) + 1)) * sqrt (2 * x))))
          atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp
          ((hz.mul_const (sqrt (2 * x))).neg))
      simpa using hExp.const_mul (g x)
  simpa [hermite, ne_of_gt hm, μ, g] using h.const_mul
    ((2 : ℝ) ^ ((m : ℝ) / 2 - 1) / ↑((m - 1).factorial))

private theorem hermite_zero (m : ℕ) (hm : 0 < m) :
    hermite m 0 =
      (2 : ℝ) ^ ((m : ℝ) / 2 - 1) / ↑((m - 1).factorial) * Gamma ((m : ℝ) / 2) := by
  rw [hermite, if_neg (ne_of_gt hm), Real.Gamma_eq_integral (s := (m : ℝ) / 2)
    (div_pos (by exact_mod_cast hm) (by norm_num))]
  simp

private theorem hermite_two_zero : hermite 2 0 = 1 := by
  rw [hermite_zero 2 (by decide)]
  norm_num [Real.Gamma_one]

private theorem hermite_three_zero : hermite 3 0 = sqrt 2 * sqrt π / 4 := by
  rw [hermite_zero 3 (by decide)]
  norm_num
  rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  ring

private theorem hermite_four_zero : hermite 4 0 = 1 / 3 := by
  rw [hermite_zero 4 (by decide)]
  norm_num [Real.Gamma_nat_eq_factorial]

private theorem cp_quad (ell c z : ℝ) (hz : 0 < z) :
    0 ≤ ell ^ 2 * cpWeight (1 / 2) 3 z 1 -
      (4 * ell * c) * cpWeight (1 / 2) 3 z 2 +
      (4 * c ^ 2) * cpWeight (1 / 2) 3 z 3 := by
  let D := (3 / 8 : ℝ) * z + (3 / 8 : ℝ) * z ^ 2 + (1 / 8 : ℝ) * z ^ 3
  have hD : 0 < D := by dsimp [D]; positivity
  have hdenom : (∑ j ∈ Finset.range 4, factorialCoefficient (1 / 2) 3 j * z ^ j) = D := by
    norm_num [Finset.sum_range_succ, factorialCoefficient, D]
  simp only [cpWeight]
  norm_num
  rw [hdenom]
  convert (show 0 ≤ ((1 / 2 * z) / D) * (ell - 2 * c * (1 / 2 * z)) ^ 2 by positivity) using 1
  ring

private theorem half_conditional_quad (ell c : ℝ) (hell : 0 < ell)
    (H : Representation (1 / 2) levyDensity (Measure.dirac ell) 3) :
    0 ≤ hermite 4 ell - 2 * c * hermite 3 ell + c ^ 2 * hermite 2 ell := by
  obtain ⟨μ, _, hμ, _, hmix⟩ := H
  obtain ⟨h1, e1⟩ := hmix 1 (by decide) (by decide)
  obtain ⟨h2, e2⟩ := hmix 2 (by decide) (by decide)
  obtain ⟨h3, e3⟩ := hmix 3 (by decide) (by decide)
  norm_num [MeasureTheory.integral_dirac, pkWeight] at e1 e2 e3
  have hpos : 0 ≤ ∫ z, (ell ^ 2 * cpWeight (1 / 2) 3 z 1 -
      (4 * ell * c) * cpWeight (1 / 2) 3 z 2 +
      (4 * c ^ 2) * cpWeight (1 / 2) 3 z 3) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hμ] with z hz
    exact cp_quad ell c z hz
  let a := fun z => ell ^ 2 * cpWeight (1 / 2) 3 z 1
  let b := fun z => (4 * ell * c) * cpWeight (1 / 2) 3 z 2
  let d := fun z => (4 * c ^ 2) * cpWeight (1 / 2) 3 z 3
  have ha : Integrable a μ := h1.const_mul _
  have hb : Integrable b μ := h2.const_mul _
  have hd : Integrable d μ := h3.const_mul _
  change 0 ≤ ∫ z, (a - b) z + d z ∂μ at hpos
  rw [integral_add (ha.sub hb) hd, integral_sub' ha hb] at hpos
  simp only [a, b, d, integral_const_mul] at hpos
  rw [← e1, ← e2, ← e3] at hpos
  have hscale : 0 < 4 * ell ^ 2 := by positivity
  apply nonneg_of_mul_nonneg_right _ hscale
  convert hpos using 1 <;> first | rfl | ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2111_02731.main) := by
  intro H
  let c := sqrt 2 * sqrt π / 4
  have h := ((hermite_limit 4 (by decide)).sub
    ((hermite_limit 3 (by decide)).const_mul (2 * c))).add
      ((hermite_limit 2 (by decide)).const_mul (c ^ 2))
  have hstable : StableDensity (1 / 2) levyDensity := by simp [StableDensity]
  have hconditioned (ell : ℝ) (hell : 0 < ell) :
      Representation (1 / 2) levyDensity (Measure.dirac ell) 3 :=
    H (1 / 2) levyDensity (by norm_num) (by norm_num) hstable
      (Measure.dirac ell) (by infer_instance) (by simpa using hell) 3 (by decide)
  have hlim : 0 ≤ hermite 4 0 - (2 * c) * hermite 3 0 + c ^ 2 * hermite 2 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h
      (fun j => half_conditional_quad _ c (by positivity) (hconditioned _ (by positivity)))
  rw [hermite_four_zero, hermite_three_zero, hermite_two_zero] at hlim
  change 0 ≤ 1 / 3 - (2 * c) * c + c ^ 2 * 1 at hlim
  have hc : c ^ 2 = π / 8 := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
    ring
  nlinarith [Real.pi_gt_three]

end
