import OMAStatements.S_mo_267607

-- Proof against a statement another account has sent (pull request 146057); not merged yet.
-- lam <= 2: V >= (x^2 - y^2)^2 >= 0. V >= 0 forces V(1,1) = 2 - lam >= 0.
-- lam > 2: V(t,t) = (2 - lam) t^4, which goes below any M.

open OMA.S_mo_267607

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  refine ⟨⟨fun h => ?_, fun h x y => ?_⟩, fun h M => ?_⟩
  · have := h 1 1
    simp [V] at this
    linarith
  · simp only [V]
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y), mul_nonneg (sq_nonneg (x * y))
      (by linarith : (0 : ℝ) ≤ 2 - lam)]
  · set t : ℝ := |M| / (lam - 2) + 1 with ht
    have hl : 0 < lam - 2 := by linarith
    have ht1 : 1 ≤ t := by
      have : 0 ≤ |M| / (lam - 2) := div_nonneg (abs_nonneg M) hl.le
      linarith
    have ht4 : t ≤ t ^ 4 := by
      have h1 : t ^ 1 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
      simpa using h1
    refine ⟨t, t, ?_⟩
    simp only [V]
    have hkey : (lam - 2) * t > |M| := by
      rw [ht, mul_add, mul_div_cancel₀ _ hl.ne', mul_one]
      linarith
    have hM : -|M| ≤ M := neg_abs_le M
    nlinarith [mul_le_mul_of_nonneg_left ht4 hl.le]
