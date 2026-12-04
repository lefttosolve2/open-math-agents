import OMAStatements.S_mse_4906692

open Filter

namespace OMA.MSE4906692P
open OMA.S_mse_4906692

theorem term_nonneg (n : ℕ) : 0 ≤ term n := by
  unfold term
  positivity

theorem bound (C s : ℝ) (hC : 0 < C) (h : ∀ n : ℕ, 0 < n → C * (n : ℝ)^s ≤ |Real.sin n|)
    (n : ℕ) : term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [term, Nat.cast_zero]
    have : (0 : ℝ) ≤ (0 : ℝ) ^ (-(3 + 2 * s)) := Real.rpow_nonneg le_rfl _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, div_zero]
    positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := h n hn
  have hs : 0 < C * (n : ℝ) ^ s := mul_pos hC (Real.rpow_pos_of_pos hnpos s)
  have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ Real.sin n ^ 2 := by
    rw [← sq_abs (Real.sin n)]
    exact pow_le_pow_left₀ hs.le h1 2
  have key : (n : ℝ) ^ (-(3 + 2 * s)) = 1 / ((n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2) := by
    rw [Real.rpow_neg hnpos.le, Real.rpow_add hnpos, one_div,
      show (2 : ℝ) * s = s * (2 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hnpos.le]
    norm_num
  rw [key]
  unfold term
  have hpos : 0 < (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by positivity
  calc 1 / ((n : ℝ) ^ 3 * Real.sin n ^ 2) ≤ 1 / ((n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2) := by
        apply one_div_le_one_div_of_le hpos
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (C ^ 2)⁻¹ * (1 / ((n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2)) := by
        field_simp

end OMA.MSE4906692P

open OMA.S_mse_4906692 OMA.MSE4906692P in
theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hlim : Tendsto (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s))) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 3 + 2 * s by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa using this.const_mul (C ^ 2)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      term_nonneg (bound C s hC h)
  · have hsum : Summable (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s))) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    exact hsum.of_nonneg_of_le term_nonneg (bound C s hC h)
