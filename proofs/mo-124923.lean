import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ 0) = (1 - x)⁻¹ := by
    simp only [pow_zero, mul_one, OMA.S_mo_124923.e0]
    exact tsum_geometric_of_abs_lt_one hx
  have hne : ∀ i, i ≠ 0 → OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i) = 1 := by
    intro i hi
    rw [zero_pow hi, mul_zero, OMA.S_mo_124923.e0,
      tsum_geometric_of_abs_lt_one (by simp)]
    simp
  have h := hasProd_single (f := fun i : ℕ => OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i)) 0 hne
  rw [h0] at h
  exact h
