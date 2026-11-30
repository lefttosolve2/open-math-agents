import OMAStatements.S_mo_61946

-- Substitute a = s^2, b = t^3, 2 = u^3, clear denominators; the gap is 2 s^2 (1 - s x)^2 + 2 s^2 t^3 x^2 (x + 1)
-- + t^3 (u t x - 1)^2 (u t x + 2), modulo u^3 = 2.
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_61946.main := by
  intro x a b hx ha hb
  have h (c : ℝ) (hc : 0 < c) : 0 ≤ c ^ ((1:ℝ)/3) ∧ (c ^ ((1:ℝ)/3)) ^ 3 = c :=
    ⟨by positivity, by rw [← rpow_natCast, ← rpow_mul hc.le]; norm_num⟩
  obtain ⟨hu, hu3⟩ := h 2 two_pos
  obtain ⟨ht, hb3⟩ := h b hb
  have hs := sq_sqrt ha.le
  generalize √a = s at *
  generalize b ^ ((1:ℝ)/3) = t at *
  generalize (2:ℝ) ^ ((1:ℝ)/3) = u at *
  subst a b
  field_simp
  nlinarith [mul_pos ha hb, pow_pos hx 3, sq_nonneg (1 - s*x),
    mul_nonneg (sq_nonneg (u*t*x-1)) (add_nonneg (mul_nonneg (mul_nonneg hu ht) hx.le) zero_le_two),
    congrArg (t^6*x^3 * ·) hu3]
