import OMAStatements.S_mo_431996

-- Credit: @Oceanswave
/-! Direct proof of `mo-431996`: commuting (diagonal) case of the trace inequality. -/

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  refine Finset.sum_le_sum fun i _ => ?_
  have hai := ha i; have hbi := hb i; have hci := hc i; have habi := hab i
  have hcc : 0 ≤ c i * c i := mul_nonneg hci hci
  have hcac : 0 ≤ c i * a i * c i := mul_nonneg (mul_nonneg hci hai) hci
  have h1 : a i ^ s * b i ≤ b i ^ s := by
    nlinarith [Real.rpow_le_one hai (by linarith) hs0.le, Real.self_le_rpow_of_le_one hbi (by linarith) hs1.le]
  rw [Real.rpow_add' hcac (show (1 : ℝ) + s ≠ 0 by linarith), Real.rpow_one,
    show (c i * a i * c i) ^ s = (c i * c i) ^ s * a i ^ s by rw [mul_right_comm, Real.mul_rpow hcc hai],
    show (c i * b i * c i) ^ s = (c i * c i) ^ s * b i ^ s by rw [mul_right_comm, Real.mul_rpow hcc hbi]]
  calc (c i * a i * c i) * ((c i * c i) ^ s * a i ^ s) * b i
      = (c i * a i * c i) * (c i * c i) ^ s * (a i ^ s * b i) := by ring
    _ ≤ (c i * a i * c i) * (c i * c i) ^ s * b i ^ s := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcac (Real.rpow_nonneg hcc s))
    _ = (c i * c i) ^ s * b i ^ s * (c i * a i * c i) := by ring
