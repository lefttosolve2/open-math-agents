import OMAStatements.S_mo_412115

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hbounds hs hw hG hVR hDR
  let C := max 1 (A ^ 2 + B)
  have hC : 1 ≤ C := le_max_left _ _
  have hc : A ^ 2 + B ≤ C := le_max_right _ _
  have hR2 : 0 < R ^ 2 := by positivity
  have ha : C ≤ α / R ^ 2 := (le_div_iff₀ hR2).2 hα
  have ha0 : 0 ≤ α := le_trans (by positivity : 0 ≤ C * R ^ 2) hα
  have hc2 : C ≤ (α / R ^ 2) ^ 2 := by
    calc
      C ≤ C * C := by nlinarith
      _ ≤ (α / R ^ 2) ^ 2 := by rw [pow_two]; exact mul_le_mul ha ha (zero_le_one.trans hC) ((zero_le_one.trans hC).trans ha)
  let U (x : X) := w x ^ 2 * ‖f x‖ ^ 2
  let V (x : X) := (z x * q x + p x ^ 2) * ‖f x‖ ^ 2
  let W (x : X) := (p x : ℂ) * star (f x) * D x
  have boundV (x : X) : |V x| ≤ (B + A ^ 2) * U x := by
    by_cases hf : f x = 0
    · simp [V, U, hf]
    obtain ⟨hz, hp, hq, _⟩ := hbounds x
    have h1 := hs x hf
    have hz0 : 0 ≤ w x := zero_le_one.trans h1
    have hp2 : p x ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs (p x)]
      gcongr
    have hqz : |z x * q x| ≤ w x * B := by
      rw [abs_mul]
      gcongr
    have hsum : |z x * q x + p x ^ 2| ≤ (B + A ^ 2) * w x ^ 2 := by
      calc
        _ ≤ |z x * q x| + |p x ^ 2| := abs_add_le _ _
        _ ≤ w x * B + A ^ 2 := by rw [abs_of_nonneg (sq_nonneg (p x))]; exact add_le_add hqz hp2
        _ ≤ _ := by
          have hsq : w x ≤ w x ^ 2 := by nlinarith
          have hsq' : 1 ≤ w x ^ 2 := h1.trans hsq
          nlinarith [mul_le_mul_of_nonneg_right hsq hB,
            mul_le_mul_of_nonneg_right hsq' (sq_nonneg A)]
    rw [show |V x| = |z x * q x + p x ^ 2| * ‖f x‖ ^ 2 by simp [V, abs_mul]]
    dsimp [U]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  have boundW (x : X) : 8 * α / R * ‖W x‖ ≤
      4 * α * A ^ 2 * U x + 4 * α / R ^ 2 * G x ^ 2 := by
    have hGx : 0 ≤ G x := (norm_nonneg _).trans (hbounds x).2.2.2
    by_cases hf : f x = 0
    · simp [W, U, hf]
      positivity
    have h1 := hs x hf
    have hFW : ‖f x‖ ≤ w x * ‖f x‖ := by
      simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))
    have hnorm : ‖W x‖ ≤ A * (w x * ‖f x‖) * G x := by
      simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
      exact mul_le_mul (mul_le_mul (hbounds x).2.1 hFW (norm_nonneg _) hA)
        (hbounds x).2.2.2 (norm_nonneg _) (by positivity)
    have hy := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 8 * α / R)
    have hsq := mul_nonneg (show 0 ≤ 4 * α by positivity)
      (sq_nonneg (A * (w x * ‖f x‖) - G x / R))
    dsimp [U]
    apply hy.trans
    apply sub_nonneg.mp
    convert hsq using 1
    field_simp
    <;> ring
  have hVint : |∫ x, V x ∂μ| ≤ ∫ x, |V x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := V) (μ := μ)
  have hWint := norm_integral_le_integral_norm (f := W) (μ := μ)
  have hscaleV : 0 ≤ 2 * α := by positivity
  have hscaleW : 0 ≤ 8 * α / R := by positivity
  have hsum (x : X) : 2 * α * |V x| + 8 * α / R * ‖W x‖ ≤
      (16 * α ^ 3 / R ^ 4 * U x + 8 * α / R ^ 2 * G x ^ 2) / 2 := by
    have hval := mul_le_mul_of_nonneg_left (boundV x) hscaleV
    have hcoeff : 2 * α * (B + A ^ 2) + 4 * α * A ^ 2 ≤ 8 * α ^ 3 / R ^ 4 := by
      have hsum' : 2 * (B + A ^ 2) + 4 * A ^ 2 ≤ 8 * (α / R ^ 2) ^ 2 := by
        nlinarith
      calc
        _ = α * (2 * (B + A ^ 2) + 4 * A ^ 2) := by ring
        _ ≤ α * (8 * (α / R ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hsum' ha0
        _ = _ := by ring
    have hprod := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ U x by dsimp [U]; positivity)
    linear_combination hval + boundW x + hprod
  have hI : Integrable (fun x => 2 * α * |V x| + 8 * α / R * ‖W x‖) μ :=
    (hVR.abs.const_mul _).add (hDR.norm.const_mul _)
  have hJ : Integrable (fun x => (16 * α ^ 3 / R ^ 4 * U x + 8 * α / R ^ 2 * G x ^ 2) / 2) μ :=
    ((hw.const_mul _).add (hG.const_mul _)).div_const _
  have hi := integral_mono hI hJ hsum
  rw [integral_add (hVR.abs.const_mul _) (hDR.norm.const_mul _), integral_const_mul,
    integral_const_mul, integral_div, integral_add (hw.const_mul _) (hG.const_mul _),
    integral_const_mul, integral_const_mul] at hi
  change |2 * α * (∫ x, V x ∂μ)| + ‖(8 * α / R : ℝ) • (Complex.I * (∫ x, W x ∂μ))‖ ≤ _
  rw [abs_mul, abs_of_nonneg hscaleV, norm_smul, Real.norm_of_nonneg hscaleW,
    norm_mul, Complex.norm_I, one_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hVint hscaleV)
    (mul_le_mul_of_nonneg_left hWint hscaleW)).trans hi
