import OMAReductions.R_mo_390388_R1
-- Step mo-390388.R1.H1: hypothesis H1 of reduction mo-390388.R1
-- Credit: @ehsanmok

/-!
Gauss's invariance of the complete elliptic integral under the AGM step.
Proof: the substitution t = arctan (x / b) turns the trigonometric integral into
the integral over (0, +inf) of 1 / sqrt ((x^2 + a^2) (x^2 + b^2)); then the
substitution y = (x - a b / x) / 2 from (0, +inf) onto the real line (D. J. Newman)
relates the integrals for (a, b) and ((a + b) / 2, sqrt (a b)).
-/

namespace AGMStep
open Real MeasureTheory Set

theorem img1 (b : ℝ) (hb : 0 < b) :
    (fun x : ℝ => arctan (x / b)) '' Ioi 0 = Ioo 0 (π / 2) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : 0 < x / b := div_pos hx hb
    exact ⟨by simpa using Real.arctan_strictMono hx', Real.arctan_lt_pi_div_two _⟩
  · rintro ⟨h0, h1⟩
    refine ⟨b * tan t, mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1), ?_⟩
    show arctan (b * tan t / b) = t
    rw [mul_div_cancel_left₀ _ hb.ne', Real.arctan_tan (by linarith) h1]

theorem trigK (a b : ℝ) (_ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..π / 2, (√(b^2 + (a^2-b^2) * cos t ^ 2))⁻¹
      = ∫ x in Ioi (0 : ℝ), (√((x^2 + a^2) * (x^2 + b^2)))⁻¹ := by
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, ← img1 b hb,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (f' := fun x => b / (b^2 + x^2))]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul]
    rw [Real.cos_sq_arctan]
    have key : (x^2 + a^2) * (x^2 + b^2)
        = ((x^2 + b^2) / b)^2 * (b^2 + (a^2-b^2) * (1 / (1 + (x / b)^2))) := by
      field_simp
      ring
    rw [key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), abs_of_pos (by positivity),
      mul_inv, inv_div, add_comm (x^2) (b^2)]
  · intro x _
    have h := ((hasDerivAt_id x).div_const b).arctan
    have e : 1 / (1 + (id x / b)^2) * (1 / b) = b / (b^2 + x^2) := by
      simp only [id]
      field_simp
    rw [e] at h
    exact h.hasDerivWithinAt
  · intro x _ y _ hxy
    have := Real.arctan_injective hxy
    field_simp at this
    exact this

theorem img2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (fun x : ℝ => (x - a * b * x⁻¹) / 2) '' Ioi 0 = univ := by
  apply eq_univ_of_forall
  intro y
  have hab : 0 < a * b := mul_pos ha hb
  have hr := Real.sq_sqrt (show 0 ≤ y^2 + a * b by positivity)
  have hr0 := Real.sqrt_nonneg (y^2 + a * b)
  have hpos : 0 < y + √(y^2 + a * b) := by
    by_contra hneg
    nlinarith
  refine ⟨y + √(y^2 + a * b), hpos, ?_⟩
  show (y + √(y^2 + a * b) - a * b * (y + √(y^2 + a * b))⁻¹) / 2 = y
  field_simp
  linear_combination hr

theorem newman (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ y : ℝ, (√((y^2 + ((a + b) / 2)^2) * (y^2 + a * b)))⁻¹
      = 2 * ∫ x in Ioi (0 : ℝ), (√((x^2 + a^2) * (x^2 + b^2)))⁻¹ := by
  rw [← setIntegral_univ, ← img2 a b ha hb,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f' := fun x => (1 + a * b / x^2) / 2), ← integral_const_mul]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    have hab : 0 < a * b := mul_pos ha hb
    simp only [smul_eq_mul]
    have key : (((x - a * b * x⁻¹) / 2)^2 + ((a + b) / 2)^2) * (((x - a * b * x⁻¹) / 2)^2 + a * b)
        = ((x^2 + a * b) / (4 * x^2))^2 * ((x^2 + a^2) * (x^2 + b^2)) := by
      field_simp
      ring
    have e : (1 + a * b / x^2) / 2 * ((x^2 + a * b) / (4 * x^2))⁻¹ = 2 := by
      have : 0 < x^2 + a * b := by positivity
      field_simp
      ring
    rw [key, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), abs_of_pos (by positivity),
      mul_inv, ← mul_assoc, e]
  · intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h := (((hasDerivAt_id x).sub ((hasDerivAt_inv hx0).const_mul (a * b))).div_const 2)
    have e : (1 - a * b * (-(x^2)⁻¹)) / 2 = (1 + a * b / x^2) / 2 := by
      field_simp
      ring
    rw [e] at h
    exact h.hasDerivWithinAt
  · intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hab : 0 < a * b := mul_pos ha hb
    simp only at hxy
    field_simp at hxy
    have h2 : (x - y) * (x * y + a * b) = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · nlinarith [mul_pos hx0 hy0]

theorem fold (m c : ℝ) :
    ∫ y : ℝ, (√((y^2 + m^2) * (y^2 + c)))⁻¹
      = 2 * ∫ x in Ioi (0 : ℝ), (√((x^2 + m^2) * (x^2 + c)))⁻¹ := by
  have h := integral_comp_abs (f := fun y : ℝ => (√((y^2 + m^2) * (y^2 + c)))⁻¹)
  simpa only [sq_abs] using h

theorem gauss (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..π / 2, (√(b^2 + (a^2-b^2) * cos t ^ 2))⁻¹
      = ∫ t in (0 : ℝ)..π / 2,
          (√(√(a*b)^2 + (((a+b)/2)^2-√(a*b)^2) * cos t ^ 2))⁻¹ := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [trigK a b ha hb, trigK ((a + b) / 2) (√(a * b)) (by positivity) (Real.sqrt_pos.mpr hab),
    Real.sq_sqrt hab.le]
  have h2 := newman a b ha hb
  have h3 := fold ((a + b) / 2) (a * b)
  linarith

end AGMStep

theorem OMA.solution : OMA.R_mo_390388_R1.H1 := by
  intro a b hb hba
  beta_reduce
  rw [AGMStep.gauss a b (hb.trans_le hba) hb]
