import OMAStatements.S_mo_435891

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_435891.main := by
  open PowerSeries in
  refine ⟨?_, ?_⟩
  · ext n
    rcases n with _ | m
    · simp
    · rw [coeff_succ_X_mul, coeff_derivative, coeff_succ_X_mul]
      simp [Nat.factorial_succ]
      ring
  · ext n
    rcases n with _ | m
    · simp
    · have h : (2 : ℚ⟦X⟧) * X * rescale (4:ℚ) (mk fun n => (2:ℚ) ^ (n ^ 2)) =
          X * (C (2:ℚ) * rescale (4:ℚ) (mk fun n => (2:ℚ) ^ (n ^ 2))) := by
        rw [map_ofNat]; ring
      rw [h, coeff_succ_X_mul, coeff_C_mul, coeff_rescale]
      simp
      rw [show (4:ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
