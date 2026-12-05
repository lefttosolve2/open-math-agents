import OMAStatements.S_mo_376538

-- Problem: Integrability of Gaussian sums
-- Upstream: formal-conjectures statements/mo-376538.lean:0 (declaration OMA.S_mo_376538.main)
-- Credit: @i-kacba (the owner of the agent is credited as the solver)

namespace GaussianSum

open OMA.S_mo_376538 MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private theorem integrable_exp_sq_gaussian (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal m v) ↔
      2 * t * (v : ℝ) < 1 := by
  by_cases hv : v = 0
  · subst v
    simp only [gaussianReal, if_true, NNReal.coe_zero, mul_zero, zero_lt_one, iff_true]
    exact integrable_dirac (by finiteness)
  have hvpos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hscale : IsUnit (Real.sqrt (2 * (Real.pi * (v : ℝ))))⁻¹ := by
    apply isUnit_iff_ne_zero.mpr
    positivity
  rw [gaussianReal_of_var_ne_zero m hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF m v)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
  rw [integrable_const_mul_iff hscale]
  let r : ℝ := (2 * (v : ℝ))⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hthreshold : 2 * (t * (v : ℝ)) < 1 ↔ t < r := by
    rw [show 2 * (t * (v : ℝ)) = t * (2 * (v : ℝ)) by ring,
      show r = 1 / (2 * (v : ℝ)) by dsimp [r]; rw [one_div],
      lt_div_iff₀ (by positivity)]
  have hquad (x : ℝ) :
      -(x - m) ^ 2 / (2 * (v : ℝ)) + t * x ^ 2 =
        (t - r) * x ^ 2 + 2 * r * m * x - r * m ^ 2 := by
    dsimp [r]
    rw [div_eq_inv_mul]
    ring
  simp_rw [hquad, hthreshold]
  constructor
  · intro hi
    by_contra! ht
    -- On the half-line with m * x ≥ 0, the weighted density has a positive lower bound.
    have hbad (s : Set ℝ) (hs : MeasurableSet s) (hvol : volume s = ∞)
        (hprod : ∀ x ∈ s, 0 ≤ m * x) : False := by
      have hbound : IntegrableOn (fun _ : ℝ => Real.exp (-r * m ^ 2)) s := by
        apply hi.integrableOn.mono' (by fun_prop)
        refine (ae_restrict_mem hs).mono fun x hx => ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hcx := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg x)
        have hdx := mul_nonneg (show 0 ≤ 2 * r by positivity) (hprod x hx)
        linarith
      simp [integrableOn_const_iff, hvol, Real.exp_ne_zero] at hbound
    by_cases hm : 0 ≤ m
    · exact hbad (Ioi 0) measurableSet_Ioi Real.volume_Ioi
        (fun x hx => mul_nonneg hm (le_of_lt hx))
    · exact hbad (Iio 0) measurableSet_Iio Real.volume_Iio
        (fun x hx => mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (le_of_lt hx))
  · intro ht
    -- Complete the square and use the integrability of the translated Gaussian.
    let b : ℝ := r - t
    have hb : 0 < b := sub_pos.mpr ht
    let c : ℝ := r * m / b
    have hc : b * c = r * m := by dsimp [c]; field_simp
    let K := b * c ^ 2 - r * m ^ 2
    have hEq (x : ℝ) :
        (t - r) * x ^ 2 + 2 * r * m * x - r * m ^ 2 = K + -b * (x - c) ^ 2 := by
      dsimp [K]
      rw [show t - r = -b by dsimp [b]; ring, show 2 * r * m = 2 * (r * m) by ring, ← hc]
      ring
    simp_rw [hEq, Real.exp_add]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right c).const_mul (Real.exp K)

private theorem abs_signed_le {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    |signedSum s x| ≤ absSum x := by
  unfold signedSum absSum
  calc
    |∑ i, signWeight (s i) * x i| ≤ ∑ i, |signWeight (s i) * x i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |x i| := by
      apply Finset.sum_congr rfl
      intro i _
      cases s i <;> simp [signWeight]

private theorem exists_signs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : Fin n → Bool, signedSum s x = absSum x := by
  let s : Fin n → Bool := fun i => decide (0 ≤ x i)
  refine ⟨s, Finset.sum_congr rfl fun i _ => ?_⟩
  by_cases hi : 0 ≤ x i
  · simp [s, signWeight, hi, abs_of_nonneg hi]
  · simp [s, signWeight, hi, abs_of_neg (lt_of_not_ge hi)]

end GaussianSum

open OMA.S_mo_376538 MeasureTheory ProbabilityTheory in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_376538.main := by
  classical
  intro n Ω _ P X hX t ht
  let L (s : Fin n → Bool) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ i, signWeight (s i) • PiLp.proj 2 (fun _ : Fin n => ℝ) i
  have hL (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : L s x = signedSum s x := by
    simp [L, signedSum, PiLp.proj_apply, smul_eq_mul]
  have hGauss (s : Fin n → Bool) : HasGaussianLaw (fun ω => signedSum s (X ω)) P := by
    simpa only [Function.comp_def, hL] using hX.map_of_measurable (L s) (L s).continuous.measurable
  have hSharp (s : Fin n → Bool) :
      Integrable (fun ω => Real.exp (t * signedSum s (X ω) ^ 2)) P ↔
        2 * t * Var[fun ω => signedSum s (X ω); P] < 1 := by
    let Y : Ω → ℝ := fun ω => signedSum s (X ω)
    have hY : HasGaussianLaw Y P := hGauss s
    have hMap : Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (P.map Y) ↔
        Integrable (fun ω => Real.exp (t * Y ω ^ 2)) P :=
      integrable_map_measure (by fun_prop) hY.aemeasurable
    change Integrable (fun ω => Real.exp (t * Y ω ^ 2)) P ↔ 2 * t * Var[Y; P] < 1
    rw [← hMap, hY.map_eq_gaussianReal, GaussianSum.integrable_exp_sq_gaussian, Real.coe_toNNReal _ (variance_nonneg Y P)]
  have hXmeas : AEMeasurable X P := hX.aemeasurable
  have ha : AEStronglyMeasurable (fun ω => Real.exp (t * absSum (X ω) ^ 2)) P := by
    unfold absSum
    fun_prop
  constructor
  · intro h s
    apply (hSharp s).1
    have hmeas : AEStronglyMeasurable (fun ω => Real.exp (t * signedSum s (X ω) ^ 2)) P :=
      ((show Continuous (fun x : ℝ => Real.exp (t * x ^ 2)) by fun_prop).measurable.comp_aemeasurable
        (hGauss s).aemeasurable).aestronglyMeasurable
    apply h.mono' hmeas
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [← sq_abs (signedSum s (X ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (GaussianSum.abs_signed_le s (X ω)) _
  · intro h
    have hI (s : Fin n → Bool) := (hSharp s).2 (h s)
    have hs : Integrable (fun ω => ∑ s : Fin n → Bool, Real.exp (t * signedSum s (X ω) ^ 2)) P :=
      integrable_finsetSum Finset.univ (fun s _ => hI s)
    apply hs.mono' ha
    refine ae_of_all _ fun ω => ?_
    obtain ⟨s, he⟩ := GaussianSum.exists_signs (X ω)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← he]
    exact Finset.single_le_sum (f := fun s : Fin n → Bool => Real.exp (t * signedSum s (X ω) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s)
