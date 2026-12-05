import OMAStatements.S_arxiv_2402_10657
import Mathlib

open MeasureTheory Set OMA.S_arxiv_2402_10657

theorem OMA.aux_ii (ρ : ℝ → ℝ)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ))) (r : ℝ) (hr : 0 < r) :
    IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
  exact hInt.mono_set Ioc_subset_Ioi_self

theorem OMA.aux_A (ρ : ℝ → ℝ) (hρ : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ))) (r : ℝ) (hr : 0 < r) :
    0 ≤ enclosedMass ρ r ∧ enclosedMass ρ r ≤ totalMass ρ := by
  have hpi := Real.pi_pos
  unfold enclosedMass totalMass
  constructor
  · apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg hr.le
    intro t ht
    exact mul_nonneg (sq_nonneg t) (hρ t ht.1)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [intervalIntegral.integral_of_le hr.le]
    apply setIntegral_mono_set hInt
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => mul_nonneg (sq_nonneg t) (hρ t (le_of_lt ht)))
    · exact (Ioc_subset_Ioi_self).eventuallyLE

theorem OMA.aux_B (ρ : ℝ → ℝ)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ))) (σ : ℝ)
    (hσ : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
    enclosedMass ρ r ≤ 4 * Real.pi * (σ * r ^ 3 / 3) := by
  have hpi := Real.pi_pos
  unfold enclosedMass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : ∫ t in (0:ℝ)..r, t ^ 2 * ρ t ≤ ∫ t in (0:ℝ)..r, t ^ 2 * σ := by
    apply intervalIntegral.integral_mono_on hr.le (OMA.aux_ii ρ hInt r hr)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t ht
      exact mul_le_mul_of_nonneg_left (hσ t ht.1) (sq_nonneg t)
  have h2 : ∫ t in (0:ℝ)..r, t ^ 2 * σ = σ * r ^ 3 / 3 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]
    push_cast
    ring
  linarith

theorem OMA.aux_core (ρ : ℝ → ℝ) (hρ : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r)
    (hInt : IntegrableOn (fun t => t ^ 2 * ρ t) (Ioi (0 : ℝ)))
    (hMass : 0 < totalMass ρ) (σ : ℝ) (hσ : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
    2 * enclosedMass ρ r / r ≤ (σ / criticalDensity (totalMass ρ)) ^ ((1 : ℝ) / 3) := by
  have hpi := Real.pi_pos
  obtain ⟨hA0, hA1⟩ := OMA.aux_A ρ hρ hInt r hr
  have hB := OMA.aux_B ρ hInt σ hσ r hr
  have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
  generalize enclosedMass ρ r = m at hA0 hA1 hB ⊢
  generalize totalMass ρ = M at hMass hA1 ⊢
  have hu0 : 0 ≤ 2 * m / r := by positivity
  have hM0 : 0 ≤ 2 * M / r := by positivity
  have hu1 : 2 * m / r ≤ 2 * M / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith
  have hu2 : 2 * m / r ≤ 8 * Real.pi / 3 * σ * r ^ 2 := by
    rw [div_le_iff₀ hr]
    nlinarith
  have hcube : (2 * m / r) ^ 3 ≤ σ / criticalDensity M := by
    have e : σ / criticalDensity M
        = (2 * M / r) * (2 * M / r) * (8 * Real.pi / 3 * σ * r ^ 2) := by
      unfold criticalDensity
      field_simp
      ring
    rw [e]
    have e3 : (2 * m / r) ^ 3 = (2 * m / r) * (2 * m / r) * (2 * m / r) := by ring
    rw [e3]
    exact mul_le_mul (mul_le_mul hu1 hu1 hu0 hM0) hu2 hu0 (mul_nonneg hM0 hM0)
  have hroot : 2 * m / r = ((2 * m / r) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]
    norm_num
  rw [hroot]
  exact Real.rpow_le_rpow (by positivity) hcube (by norm_num)

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hpi := Real.pi_pos
  have hM : 0 < M := hMass
  have hσM : 0 < σM := by
    show 0 < criticalDensity M
    unfold criticalDensity
    positivity
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ _ r hr
    exact OMA.aux_core ρ hρ hInt hMass σ hσ r hr
  · intro σ hσ hlt r hr
    refine ⟨OMA.aux_core ρ hρ hInt hMass σ hσ r hr, ?_⟩
    have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
    exact Real.rpow_lt_one (div_nonneg hσ0 hσM.le) ((div_lt_one hσM).mpr hlt) (by norm_num)
  · intro hσ r hr hu
    obtain ⟨hA0, hA1⟩ := OMA.aux_A ρ hρ hInt r hr
    have hB := OMA.aux_B ρ hInt σM hσ r hr
    have hr0 : r ≠ 0 := hr.ne'
    rw [div_eq_iff hr0] at hu
    have hm : enclosedMass ρ r = r / 2 := by linarith
    rw [hm] at hA1 hB
    have hA1' : r / 2 ≤ M := hA1
    have h1 : r ≤ 2 * M := by linarith
    have e : 4 * Real.pi * (σM * r ^ 3 / 3) = r ^ 3 / (8 * M ^ 2) := by
      show 4 * Real.pi * (criticalDensity M * r ^ 3 / 3) = _
      unfold criticalDensity
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)] at hB
    have h2 : 4 * M ^ 2 ≤ r ^ 2 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_pos hr (sub_pos.mpr hcon)]
    have h3 : 2 * M ≤ r := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_pos hM (sub_pos.mpr hcon), mul_pos hr (sub_pos.mpr hcon)]
    linarith
