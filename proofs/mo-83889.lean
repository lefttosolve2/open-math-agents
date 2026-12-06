import OMAStatements.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  let f : ℕ → ℝ := fun n => OMA.S_mo_83889.L n 0 * 0 ^ n
  have hsum1 : HasSum f 1 := by
    have hs : HasSum f (f 0) := by
      refine hasSum_single (f := f) 0 ?_
      intro n hn
      dsimp [f]
      rw [zero_pow hn, mul_zero]
    have hf0 : f 0 = 1 := by
      dsimp [f]
      simp [OMA.S_mo_83889.L, Finset.sum_range_succ]
    rwa [hf0] at hs
  have hh : HasSum f (-1) := by
    have h0 := h 0 0 (by norm_num)
    have hrhs : ((0 - 1 : ℝ)⁻¹ * Real.exp (-(0 * 0) / (0 - 1))) = -1 := by
      norm_num [Real.exp_zero]
    rwa [hrhs] at h0
  have hEq : (1 : ℝ) = -1 := hsum1.unique hh
  have hneq : (1 : ℝ) ≠ -1 := by norm_num
  exact hneq hEq
