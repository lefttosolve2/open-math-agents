import OMAStatements.S_arxiv_2402_10657
import Mathlib

/-!
Write J r for the radial integral up to r and I for the total radial integral. Nonnegativity
of the integrand gives 0 ≤ J r ≤ I, and the density cap gives J r ≤ σ r^3 / 3. With
y = 2 m(r) / r this yields y ≤ 2M/r and y ≤ (8πσ/3) r^2, hence y^3 ≤ σ/σM, and the cube root
gives the bound. At the critical cap with y = 1 the two bounds force r ≤ 2M ≤ r.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hM : M = 4 * Real.pi * (∫ t in Ioi (0 : ℝ), t ^ 2 * ρ t) := rfl
  have hσM : σM = 3 / (32 * Real.pi * M ^ 2) := rfl
  have hMpos : 0 < M := hMass
  have hσMpos : 0 < σM := by rw [hσM]; positivity
  have hσM3 : σM * (32 * Real.pi * M ^ 2) = 3 := by
    rw [hσM]; exact div_mul_cancel₀ 3 (by positivity)
  have hm : ∀ r, OMA.S_arxiv_2402_10657.enclosedMass ρ r
      = 4 * Real.pi * (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) := fun r => rfl
  have hJnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∫ t in (0 : ℝ)..r, t ^ 2 * ρ t := fun r hr =>
    intervalIntegral.integral_nonneg hr (fun t ht => mul_nonneg (sq_nonneg t) (hρ t ht.1))
  have hJle : ∀ r : ℝ, 0 ≤ r →
      (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) ≤ ∫ t in Ioi (0 : ℝ), t ^ 2 * ρ t := by
    intro r hr
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set hInt
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun t ht => mul_nonneg (sq_nonneg t) (hρ t (le_of_lt ht))))
      (Ioc_subset_Ioi_self).eventuallyLE
  have hJσ : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 ≤ r →
      (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) ≤ σ * r ^ 3 / 3 := by
    intro σ hσ r hr
    have h1 : (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t) ≤ ∫ t in (0 : ℝ)..r, t ^ 2 * σ :=
      intervalIntegral.integral_mono_on hr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
          (hInt.mono_set Ioc_subset_Ioi_self))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (fun t ht => mul_le_mul_of_nonneg_left (hσ t ht.1) (sq_nonneg t))
    have h2 : ∫ t in (0 : ℝ)..r, t ^ 2 * σ = σ * r ^ 3 / 3 := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      ring
    linarith
  have key : ∀ σ : ℝ, (∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) → ∀ r : ℝ, 0 < r →
      0 ≤ 2 * OMA.S_arxiv_2402_10657.enclosedMass ρ r / r ∧
      2 * OMA.S_arxiv_2402_10657.enclosedMass ρ r / r ≤ 2 * M / r ∧
      2 * OMA.S_arxiv_2402_10657.enclosedMass ρ r / r ≤ 8 * Real.pi * σ / 3 * r ^ 2 ∧
      2 * OMA.S_arxiv_2402_10657.enclosedMass ρ r / r ≤ (σ / σM) ^ ((1 : ℝ) / 3) := by
    intro σ hσ r hr
    have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
    rw [hm r]
    set y := 2 * (4 * Real.pi * (∫ t in (0 : ℝ)..r, t ^ 2 * ρ t)) / r with hy
    have hy0 : 0 ≤ y :=
      div_nonneg (mul_nonneg zero_le_two (mul_nonneg (by positivity) (hJnn r hr.le))) hr.le
    have hyB : y ≤ 2 * M / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      have := hJle r hr.le
      rw [hM]
      have hp := Real.pi_pos
      nlinarith
    have hyA : y ≤ 8 * Real.pi * σ / 3 * r ^ 2 := by
      rw [hy, div_le_iff₀ hr]
      have := mul_le_mul_of_nonneg_left (hJσ σ hσ r hr.le) (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
      linarith
    have hA0 : 0 ≤ 8 * Real.pi * σ / 3 * r ^ 2 := by positivity
    have hB0 : 0 ≤ 2 * M / r := by positivity
    have h3 : y ^ 3 ≤ σ / σM := by
      have h4 : y * (y * y) ≤ (8 * Real.pi * σ / 3 * r ^ 2) * ((2 * M / r) * (2 * M / r)) :=
        mul_le_mul hyA (mul_le_mul hyB hyB hy0 hB0) (mul_nonneg hy0 hy0) hA0
      have h5 : (8 * Real.pi * σ / 3 * r ^ 2) * ((2 * M / r) * (2 * M / r)) = σ / σM := by
        rw [hσM, div_div_eq_mul_div, eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]
        linear_combination (32 * Real.pi * σ * M ^ 2 * (r * r⁻¹ + 1)) * (mul_inv_cancel₀ hr.ne')
      calc y ^ 3 = y * (y * y) := by ring
        _ ≤ _ := h4
        _ = σ / σM := h5
    refine ⟨hy0, hyB, hyA, ?_⟩
    calc y = (y ^ 3) ^ (((3 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy0 (by norm_num)).symm
      _ ≤ (σ / σM) ^ (((3 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
      _ = (σ / σM) ^ ((1 : ℝ) / 3) := by norm_num
  refine ⟨fun σ hσ _ r hr => (key σ hσ r hr).2.2.2,
    fun σ hσ hlt r hr => ⟨(key σ hσ r hr).2.2.2, ?_⟩, ?_⟩
  · have hσ0 : 0 ≤ σ := le_trans (hρ 0 le_rfl) (hσ 0 le_rfl)
    exact Real.rpow_lt_one (div_nonneg hσ0 hσMpos.le) ((div_lt_one hσMpos).mpr hlt) (by norm_num)
  · intro hσ r hr hy1
    obtain ⟨_, hB, hA, _⟩ := key σM hσ r hr
    rw [hy1] at hB hA
    have h1 : r ≤ 2 * M := by
      have := (le_div_iff₀ hr).mp hB
      linarith
    have h2 : (2 * M) ^ 2 ≤ r ^ 2 := by
      have e : 8 * Real.pi * σM / 3 * r ^ 2 * (2 * M) ^ 2 = r ^ 2 := by
        linear_combination (r ^ 2 / 3) * hσM3
      have := mul_le_mul_of_nonneg_right hA (sq_nonneg (2 * M))
      linarith
    nlinarith
