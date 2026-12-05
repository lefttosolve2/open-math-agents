import OMAStatements.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hs_nonneg : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hx2
  have hsum_ge : 1 ≤ x + Real.sqrt (x ^ 2 - 1) := by linarith
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  constructor
  · intro hy
    rw [hy]
    refine ⟨Real.log_nonneg hsum_ge, ?_⟩
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hsum_pos]
    have hinv : (x + Real.sqrt (x ^ 2 - 1))⁻¹ = x - Real.sqrt (x ^ 2 - 1) := by
      apply inv_eq_of_mul_eq_one_right
      calc
        (x + Real.sqrt (x ^ 2 - 1)) * (x - Real.sqrt (x ^ 2 - 1))
            = x ^ 2 - Real.sqrt (x ^ 2 - 1) ^ 2 := by ring
        _ = x ^ 2 - (x ^ 2 - 1) := by rw [hs_sq]
        _ = 1 := by ring
    rw [hinv]
    ring
  · rintro ⟨hy0, hcosh⟩
    rw [Real.cosh_eq, Real.exp_neg] at hcosh
    have hexp_ge : 1 ≤ Real.exp y := Real.one_le_exp hy0
    have hexp_pos : 0 < Real.exp y := Real.exp_pos y
    have hmul : Real.exp y * (Real.exp y)⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
    have hdiff_nonneg : 0 ≤ Real.exp y - (Real.exp y)⁻¹ := by
      nlinarith [hexp_ge, hexp_pos, hmul]
    have h1 : Real.exp y + (Real.exp y)⁻¹ = 2 * x := by linarith
    have hdiff_sq : (Real.exp y - (Real.exp y)⁻¹) ^ 2 = (2 * Real.sqrt (x ^ 2 - 1)) ^ 2 := by
      calc
        (Real.exp y - (Real.exp y)⁻¹) ^ 2
            = (Real.exp y + (Real.exp y)⁻¹) ^ 2 - 4 * (Real.exp y * (Real.exp y)⁻¹) := by ring
        _ = (2 * x) ^ 2 - 4 * 1 := by rw [h1, hmul]
        _ = 4 * (x ^ 2 - 1) := by ring
        _ = 4 * Real.sqrt (x ^ 2 - 1) ^ 2 := by rw [hs_sq]
        _ = (2 * Real.sqrt (x ^ 2 - 1)) ^ 2 := by ring
    have hprod :
        (Real.exp y - (Real.exp y)⁻¹ - 2 * Real.sqrt (x ^ 2 - 1)) *
          (Real.exp y - (Real.exp y)⁻¹ + 2 * Real.sqrt (x ^ 2 - 1)) = 0 := by
      calc
        (Real.exp y - (Real.exp y)⁻¹ - 2 * Real.sqrt (x ^ 2 - 1)) *
            (Real.exp y - (Real.exp y)⁻¹ + 2 * Real.sqrt (x ^ 2 - 1))
            = (Real.exp y - (Real.exp y)⁻¹) ^ 2 - (2 * Real.sqrt (x ^ 2 - 1)) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hdiff_sq
    have hdiff : Real.exp y - (Real.exp y)⁻¹ = 2 * Real.sqrt (x ^ 2 - 1) := by
      rcases mul_eq_zero.mp hprod with h | h <;> linarith
    have hexp_eq : Real.exp y = x + Real.sqrt (x ^ 2 - 1) := by linarith
    rw [← hexp_eq, Real.log_exp]
