import OMAReductions.R_OeisA87455_conjecture_R1_H1_R1

-- Step OeisA87455.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA87455.conjecture.R1.H1.R1
-- Credit: @eraZnus
-- H1 := (∀ a b c : ℤ, b ≠ 0 → 0 < c →     (a : ℝ) * (2 * Real.log 10 * Real.pi) +       (b : ℝ) * (Real.log 3 * Real.pi) +       (c : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) ≠ 0) →   (∀ q₀ q₁ q₂ : ℚ, q₁ ≠ 0 → q₂ ≠ 0 →     (q₀ : ℝ) + (q₁ : ℝ) * Real.logb 10 (Real.sqrt 3) +       (q₂ : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi) ≠ 0)

/-! `log₁₀ √3 = log 3 / (2 log 10)`, so multiplying a rational relation
`q₀ + q₁ log₁₀ √3 + q₂ arctan √2 / π = 0` by `2 (log 10) π` and by the product of the
denominators gives an integer relation `a X + b Y + c Z = 0` with `b ≠ 0` and `c ≠ 0`
(negate all three coefficients if `c < 0`), contradicting the hypothesis. -/

theorem OMA.solution : OMA.R_OeisA87455_conjecture_R1_H1_R1.H1 := by
  intro h q0 q1 q2 hq1 hq2 heq
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hl10' : Real.log 10 ≠ 0 := hl10.ne'
  have hπ' : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlog : Real.logb 10 (Real.sqrt 3) = Real.log 3 / (2 * Real.log 10) := by
    rw [Real.logb, Real.log_sqrt (by norm_num)]
    ring
  rw [hlog] at heq
  have h0 : (q0 : ℝ) * (2 * Real.log 10 * Real.pi) + (q1 : ℝ) * (Real.log 3 * Real.pi) +
      (q2 : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) = 0 := by
    have e : (q0 : ℝ) * (2 * Real.log 10 * Real.pi) + (q1 : ℝ) * (Real.log 3 * Real.pi) +
        (q2 : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) =
        (2 * Real.log 10 * Real.pi) * ((q0 : ℝ) + (q1 : ℝ) * (Real.log 3 / (2 * Real.log 10)) +
          (q2 : ℝ) * (Real.arctan (Real.sqrt 2) / Real.pi)) := by
      field_simp
    rw [e, heq, mul_zero]
  have hd0 : (q0.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.den_ne_zero
  have hd1 : (q1.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q1.den_ne_zero
  have hd2 : (q2.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q2.den_ne_zero
  have hrel : ((q0.num * q1.den * q2.den : ℤ) : ℝ) * (2 * Real.log 10 * Real.pi) +
      ((q1.num * q0.den * q2.den : ℤ) : ℝ) * (Real.log 3 * Real.pi) +
      ((q2.num * q0.den * q1.den : ℤ) : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) = 0 := by
    have e2 : ((q0.num * q1.den * q2.den : ℤ) : ℝ) * (2 * Real.log 10 * Real.pi) +
        ((q1.num * q0.den * q2.den : ℤ) : ℝ) * (Real.log 3 * Real.pi) +
        ((q2.num * q0.den * q1.den : ℤ) : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2)) =
        ((q0.den : ℝ) * q1.den * q2.den) *
          ((q0 : ℝ) * (2 * Real.log 10 * Real.pi) + (q1 : ℝ) * (Real.log 3 * Real.pi) +
            (q2 : ℝ) * (2 * Real.log 10 * Real.arctan (Real.sqrt 2))) := by
      rw [Rat.cast_def q0, Rat.cast_def q1, Rat.cast_def q2]
      push_cast
      field_simp
    rw [e2, h0, mul_zero]
  have hn1 : q1.num ≠ 0 := Rat.num_ne_zero.2 hq1
  have hn2 : q2.num ≠ 0 := Rat.num_ne_zero.2 hq2
  have hD0 : (0 : ℤ) < q0.den := by exact_mod_cast q0.den_pos
  have hD1 : (0 : ℤ) < q1.den := by exact_mod_cast q1.den_pos
  have hD2 : (0 : ℤ) < q2.den := by exact_mod_cast q2.den_pos
  have hb : q1.num * q0.den * q2.den ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn1 hD0.ne') hD2.ne'
  rcases lt_or_gt_of_ne hn2 with hneg | hpos
  · have hc : 0 < -(q2.num * q0.den * q1.den) := by
      have : 0 < (-q2.num) * q0.den * q1.den := mul_pos (mul_pos (by omega) hD0) hD1
      linarith
    apply h (-(q0.num * q1.den * q2.den)) (-(q1.num * q0.den * q2.den))
      (-(q2.num * q0.den * q1.den)) (neg_ne_zero.2 hb) hc
    push_cast at hrel ⊢
    linarith
  · exact h _ _ _ hb (mul_pos (mul_pos hpos hD0) hD1) hrel
