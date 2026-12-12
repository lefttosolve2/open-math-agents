import OMAReductions.R_mo_390388_R1

-- Credit: @Oceanswave

namespace OMA.Leaf_mo_390388_R1_H1

open Real

private lemma landen_integral (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    (∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹) =
      ∫ t in (0 : ℝ)..π / 2,
        (√(√(a * b) ^ 2 + (((a + b) / 2) ^ 2 - √(a * b) ^ 2) * cos t ^ 2))⁻¹ := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab_pos : 0 < a + b := by linarith
  have hab_ne : a + b ≠ 0 := hab_pos.ne'
  set a₁ : ℝ := (a + b) / 2
  have ha₁ : 0 < a₁ := by positivity
  set b₁ : ℝ := √(a * b)
  have hb₁_sq : b₁ ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  set k : ℝ := (a - b) / (a + b)
  have hk_nonneg : 0 ≤ k := div_nonneg (sub_nonneg.mpr hba) hab_pos.le
  have hk_lt_one : k < 1 := (div_lt_one hab_pos).mpr (by linarith)
  have hk_sq_lt_one : k ^ 2 < 1 := by nlinarith
  have hk_mul : (a + b) * k = a - b := mul_div_cancel₀ (a - b) hab_ne
  have hak : a₁ * k = (a - b) / 2 := by
    dsimp [a₁]
    linear_combination hk_mul / 2
  let R : ℝ → ℝ := fun θ => √(1 - (k * sin θ) ^ 2)
  have hsin_abs (θ : ℝ) : |k * sin θ| < 1 := by
    rw [abs_mul, abs_of_nonneg hk_nonneg]
    calc k * |sin θ| ≤ k * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hk_nonneg
      _ = k := mul_one k
      _ < 1 := hk_lt_one
  have hR_sq_pos (θ : ℝ) : 0 < 1 - (k * sin θ) ^ 2 := by
    have hlt := abs_lt.mp (hsin_abs θ)
    nlinarith
  have hR_pos (θ : ℝ) : 0 < R θ := Real.sqrt_pos.mpr (hR_sq_pos θ)
  have hR_sq (θ : ℝ) : R θ ^ 2 = 1 - (k * sin θ) ^ 2 := Real.sq_sqrt (hR_sq_pos θ).le
  have hR_plus_pos (θ : ℝ) : 0 < R θ + k * cos θ := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hRs := hR_sq θ
    have hdiff : (k * cos θ) ^ 2 < R θ ^ 2 := by
      have hrel : R θ ^ 2 - (k * cos θ) ^ 2 = 1 - k ^ 2 := by
        linear_combination hRs - k ^ 2 * hsc
      linarith
    by_contra hle
    push Not at hle
    have hprod : 0 ≤ (-k * cos θ - R θ) * (-k * cos θ + R θ) :=
      mul_nonneg (by linarith) (by linarith [hR_pos θ])
    linarith
  let φ : ℝ → ℝ := fun θ => (θ + arcsin (k * sin θ)) / 2
  let φ' : ℝ → ℝ := fun θ => (1 + k * cos θ / R θ) / 2
  have hφ_deriv (θ : ℝ) : HasDerivAt φ (φ' θ) θ := by
    have hlt := abs_lt.mp (hsin_abs θ)
    have h1 : HasDerivAt (fun x => k * sin x) (k * cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul k
    have h2 : HasDerivAt arcsin (1 / R θ) (k * sin θ) :=
      Real.hasDerivAt_arcsin (by linarith) (by linarith)
    have h3 : HasDerivAt (fun x => arcsin (k * sin x)) (1 / R θ * (k * cos θ)) θ := by
      change HasDerivAt (arcsin ∘ fun x => k * sin x) (1 / R θ * (k * cos θ)) θ
      exact h2.comp θ h1
    have h4 : HasDerivAt (fun x => x + arcsin (k * sin x))
        (1 + 1 / R θ * (k * cos θ)) θ := (hasDerivAt_id' θ).add h3
    have h5 : HasDerivAt φ ((1 + 1 / R θ * (k * cos θ)) / 2) θ := h4.div_const 2
    have h6 : (1 + 1 / R θ * (k * cos θ)) / 2 = φ' θ := by dsimp [φ']; ring
    exact h6 ▸ h5
  have hR_cont : Continuous R :=
    Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2))
  have hφ'_cont : Continuous φ' :=
    (continuous_const.add
      ((continuous_const.mul Real.continuous_cos).div hR_cont
        (fun θ => (hR_pos θ).ne'))).div_const 2
  let g : ℝ → ℝ := fun t => (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹
  have hg_rad_pos (t : ℝ) : 0 < b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2 := by
    have h1 : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    have h2 : 0 ≤ (a ^ 2 - b ^ 2) * cos t ^ 2 := mul_nonneg h1 (sq_nonneg _)
    nlinarith
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (Real.continuous_cos.pow 2)))).inv₀
      (fun t => (Real.sqrt_pos.mpr (hg_rad_pos t)).ne')
  let h : ℝ → ℝ := fun θ => (√(b₁ ^ 2 + (a₁ ^ 2 - b₁ ^ 2) * cos θ ^ 2))⁻¹
  have hh_eq (θ : ℝ) : h θ = (a₁ * R θ)⁻¹ := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have hRs := hR_sq θ
    have hrad : b₁ ^ 2 + (a₁ ^ 2 - b₁ ^ 2) * cos θ ^ 2 = (a₁ * R θ) ^ 2 := by
      have hdiff : a₁ ^ 2 - b₁ ^ 2 = (a₁ * k) ^ 2 := by
        rw [hb₁_sq, hak]
        dsimp [a₁]
        ring
      linear_combination (cos θ ^ 2 - 1) * hdiff - a₁ ^ 2 * hRs + (a₁ * k) ^ 2 * hsc
    dsimp [h]
    rw [hrad, Real.sqrt_sq (mul_nonneg ha₁.le (hR_pos θ).le)]
  have hpoint (θ : ℝ) : (g ∘ φ) θ * φ' θ = (2 : ℝ)⁻¹ * h θ := by
    have hlt := abs_lt.mp (hsin_abs θ)
    have h2φ : 2 * φ θ = θ + arcsin (k * sin θ) := by dsimp [φ]; ring
    have hcos_sq : cos (φ θ) ^ 2 = (1 + cos θ * R θ - k * sin θ ^ 2) / 2 := by
      have h2 := Real.cos_two_mul (φ θ)
      rw [h2φ, Real.cos_add, Real.cos_arcsin, Real.sin_arcsin hlt.1.le hlt.2.le] at h2
      dsimp [R]
      linarith
    have hsc := Real.sin_sq_add_cos_sq θ
    have hRs := hR_sq θ
    have hrad : b ^ 2 + (a ^ 2 - b ^ 2) * cos (φ θ) ^ 2 = (a₁ * (R θ + k * cos θ)) ^ 2 := by
      rw [hcos_sq]
      have h1 : a₁ ^ 2 + (a₁ * k) ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
        rw [hak]; dsimp [a₁]; ring
      have h2 : 2 * a₁ * (a₁ * k) = (a ^ 2 - b ^ 2) / 2 := by
        rw [hak]; dsimp [a₁]; ring
      have h3 : (a ^ 2 - b ^ 2) * k = (a - b) ^ 2 := by
        linear_combination (a - b) * hk_mul
      have h4 : (a₁ * k) ^ 2 = (a - b) ^ 2 / 4 := by
        rw [hak]; ring
      linear_combination
        -(sin θ ^ 2 / 2) * h3 + 2 * sin θ ^ 2 * h4 - h1 - (cos θ * R θ) * h2
        - a₁ ^ 2 * hRs - (a₁ * k) ^ 2 * hsc
    have hsqrt : √(b ^ 2 + (a ^ 2 - b ^ 2) * cos (φ θ) ^ 2) = a₁ * (R θ + k * cos θ) := by
      rw [hrad, Real.sqrt_sq (mul_nonneg ha₁.le (hR_plus_pos θ).le)]
    change g (φ θ) * φ' θ = (2 : ℝ)⁻¹ * h θ
    rw [hh_eq θ]
    dsimp [g, φ']
    rw [hsqrt]
    have hD1 : a₁ * (R θ + k * cos θ) ≠ 0 := mul_ne_zero ha₁.ne' (hR_plus_pos θ).ne'
    have hD2 : a₁ * R θ ≠ 0 := mul_ne_zero ha₁.ne' (hR_pos θ).ne'
    have hR_ne : R θ ≠ 0 := (hR_pos θ).ne'
    apply mul_left_cancel₀ (mul_ne_zero hD1 hD2)
    have hL : (a₁ * (R θ + k * cos θ)) * (a₁ * R θ) *
        ((a₁ * (R θ + k * cos θ))⁻¹ * ((1 + k * cos θ / R θ) / 2)) =
        a₁ * (R θ + k * cos θ) / 2 := by
      calc (a₁ * (R θ + k * cos θ)) * (a₁ * R θ) *
            ((a₁ * (R θ + k * cos θ))⁻¹ * ((1 + k * cos θ / R θ) / 2))
          = ((a₁ * (R θ + k * cos θ)) * (a₁ * (R θ + k * cos θ))⁻¹) *
            (a₁ * (R θ + R θ * (k * cos θ / R θ)) / 2) := by ring
        _ = 1 * (a₁ * (R θ + k * cos θ) / 2) := by
            rw [mul_inv_cancel₀ hD1, mul_div_cancel₀ (k * cos θ) hR_ne]
        _ = a₁ * (R θ + k * cos θ) / 2 := one_mul _
    have hR : (a₁ * (R θ + k * cos θ)) * (a₁ * R θ) * (2⁻¹ * (a₁ * R θ)⁻¹) =
        a₁ * (R θ + k * cos θ) / 2 := by
      calc (a₁ * (R θ + k * cos θ)) * (a₁ * R θ) * (2⁻¹ * (a₁ * R θ)⁻¹)
          = (a₁ * (R θ + k * cos θ)) * ((a₁ * R θ) * (a₁ * R θ)⁻¹) / 2 := by ring
        _ = (a₁ * (R θ + k * cos θ)) * 1 / 2 := by rw [mul_inv_cancel₀ hD2]
        _ = a₁ * (R θ + k * cos θ) / 2 := by ring
    exact hL.trans hR.symm
  have hh_eq_fn : h = fun θ => (a₁ * R θ)⁻¹ := funext hh_eq
  have hh_cont : Continuous h :=
    hh_eq_fn ▸ (continuous_const.mul hR_cont).inv₀ (fun θ => (mul_pos ha₁ (hR_pos θ)).ne')
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]
    rw [Real.sin_zero, mul_zero, Real.arcsin_zero, add_zero, zero_div]
  have hφπ : φ π = π / 2 := by
    dsimp [φ]
    rw [Real.sin_pi, mul_zero, Real.arcsin_zero, add_zero]
  have hsub : (∫ θ in (0 : ℝ)..π, (g ∘ φ) θ * φ' θ) = ∫ t in (0 : ℝ)..π / 2, g t := by
    have hcv := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := π) (f := φ) (f' := φ') (g := g)
      (fun θ _ => hφ_deriv θ) hφ'_cont.continuousOn hg_cont
    rwa [hφ0, hφπ] at hcv
  have hhalf : (∫ θ in (0 : ℝ)..π, (g ∘ φ) θ * φ' θ) =
      (2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..π, h θ := by
    rw [intervalIntegral.integral_congr (fun θ _ => hpoint θ), intervalIntegral.integral_const_mul]
  have hsymm : (∫ θ in π / 2..π, h θ) = ∫ θ in (0 : ℝ)..π / 2, h θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2) h π
    have hpi1 : π - π / 2 = π / 2 := by ring
    have hpi2 : π - (0 : ℝ) = π := by ring
    rw [hpi1, hpi2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [h]
    rw [Real.cos_pi_sub, neg_sq]
  have hsplit : (∫ θ in (0 : ℝ)..π, h θ) = 2 * ∫ θ in (0 : ℝ)..π / 2, h θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 2))
      (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (π / 2) π), hsymm]
    ring
  change (∫ t in (0 : ℝ)..π / 2, g t) = ∫ θ in (0 : ℝ)..π / 2, h θ
  rw [← hsub, hhalf, hsplit]
  ring

end OMA.Leaf_mo_390388_R1_H1

theorem OMA.solution : OMA.R_mo_390388_R1.H1 := by
  intro a b hb hba
  exact congrArg (· / (Real.pi / 2)) (OMA.Leaf_mo_390388_R1_H1.landen_integral a b hb hba)
