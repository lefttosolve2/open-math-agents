import OMAStatements.S_mo_260279

namespace OMA.X_mo_260279

open PowerSeries OMA.S_mo_260279

private def denFactor (k : ℕ) : ℚ := (4 * (k : ℚ) - 1) * (4 * k)

private def den (n : ℕ) : ℚ := ∏ k ∈ Finset.Icc 1 n, denFactor k

private theorem denFactor_pos {k : ℕ} (hk : 1 ≤ k) : 0 < denFactor k := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  unfold denFactor
  exact mul_pos (by linarith) (by linarith)

private theorem den_pos (n : ℕ) : 0 < den n :=
  Finset.prod_pos fun _ hk => denFactor_pos (Finset.mem_Icc.mp hk).1

private theorem den_succ (n : ℕ) : den (n+1) = den n * denFactor (n+1) := by
  exact Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) denFactor

private theorem coef_mul_four (k : ℕ) : coef (4*k) = (-1)^k / den k := by
  rw [coef, if_pos (dvd_mul_right 4 k)]
  have h : 4*k/4 = k := by omega
  rw [h]
  rfl

private theorem recurrence (m : ℕ) :
    coef (m+4) * ((m : ℚ)+4) * ((m : ℚ)+3) = -coef m := by
  by_cases h : 4 ∣ m
  · obtain ⟨k, rfl⟩ := h
    rw [show 4*k+4 = 4*(k+1) by omega, coef_mul_four, coef_mul_four, den_succ, pow_succ]
    have hf := (denFactor_pos (Nat.succ_le_succ (Nat.zero_le k))).ne'
    have hd := (den_pos k).ne'
    have hfactor : denFactor (k+1) = ((4*k:ℚ)+4)*((4*k:ℚ)+3) := by
      simp only [denFactor, Nat.cast_add, Nat.cast_one]
      ring
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hfactor] at hf ⊢
    field_simp
  · have h' : ¬ 4 ∣ m+4 := by omega
    rw [coef, if_neg h', coef, if_neg h]
    simp

private theorem z_second : d⁄dX ℚ (d⁄dX ℚ z) = -(X^2*z) := by
  ext n
  cases n with
  | zero => norm_num [coeff_derivative, coeff_X_pow_mul', z, coef]
  | succ n =>
    cases n with
    | zero => norm_num [coeff_derivative, coeff_X_pow_mul', z, coef]
    | succ n =>
      change coeff (n+2) (d⁄dX ℚ (d⁄dX ℚ z)) = coeff (n+2) (-(X^2*z))
      rw [coeff_derivative, coeff_derivative, map_neg, coeff_X_pow_mul]
      have h := recurrence n
      simp only [z, coeff_mk, Nat.cast_add, Nat.cast_one]
      rw [show n+2+1+1 = n+4 by omega]
      convert h using 1; ring

private theorem z_const : constantCoeff z = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [z, coef]

private theorem riccati :
    d⁄dX ℚ (-(d⁄dX ℚ z)*z⁻¹) = (-(d⁄dX ℚ z)*z⁻¹)^2 + X^2 := by
  have hunit : z*z⁻¹ = 1 := PowerSeries.mul_inv_cancel z (z_const ▸ one_ne_zero)
  rw [(d⁄dX ℚ).leibniz, map_neg, z_second, derivative_inv']
  simp only [smul_eq_mul]
  calc
    _ = (-(d⁄dX ℚ z)*z⁻¹)^2 + X^2*(z*z⁻¹) := by ring
    _ = _ := by rw [hunit, mul_one]

theorem result : type_of% @OMA.S_mo_260279.main := by
  refine ⟨z_second, riccati, ?_, ?_, ?_⟩
  · rw [z, coeff_mk]
    change coef (4*1) = _
    rw [coef_mul_four, den_succ]
    norm_num [den, denFactor]
  · rw [z, coeff_mk]
    change coef (4*2) = _
    rw [coef_mul_four, show den 2 = den 1 * denFactor 2 from den_succ 1,
      show den 1 = den 0 * denFactor 1 from den_succ 0]
    norm_num [den, denFactor]
  · rw [z, coeff_mk]
    change coef (4*3) = _
    rw [coef_mul_four, show den 3 = den 2 * denFactor 3 from den_succ 2,
      show den 2 = den 1 * denFactor 2 from den_succ 1,
      show den 1 = den 0 * denFactor 1 from den_succ 0]
    norm_num [den, denFactor]

end OMA.X_mo_260279

theorem OMA.solution : type_of% @OMA.S_mo_260279.main := OMA.X_mo_260279.result
