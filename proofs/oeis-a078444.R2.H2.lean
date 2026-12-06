import OMAReductions.R_oeis_a078444_R2

-- Step oeis-a078444.R2.H2: hypothesis H2 of reduction oeis-a078444.R2
-- Credit: @Whiteoak789
-- H2 := ∀ a b : ℝ, 0 < a → a ≤ b →   Real.sqrt b - Real.sqrt a < 1 → Real.sqrt (a * b) > (a + b) / 2 - 1

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab hlt
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu := Real.sq_sqrt ha.le
  have hv := Real.sq_sqrt hb.le
  have hu0 := Real.sqrt_nonneg a
  have hv0 := Real.sqrt_nonneg b
  have huv : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  rw [Real.sqrt_mul ha.le]
  nlinarith [mul_self_nonneg (Real.sqrt b - Real.sqrt a)]

