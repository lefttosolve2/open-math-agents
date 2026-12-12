import OMAStatements.S_mo_431967

open OMA.S_mo_431967


theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnonneg x hx
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f t * Real.exp 1 ≤ f t * Real.exp (Real.exp (x * t)) := by
    intro t ht
    have hft : 0 ≤ f t := hnonneg t ht
    have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
    have h1 : (1 : ℝ) ≤ Real.exp (x * t) := by
      simpa using Real.exp_le_exp.mpr hxt
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) :=
      Real.exp_le_exp.mpr h1
    exact mul_le_mul_of_nonneg_left h2 hft
  calc
    Real.exp 1 * (∫ t : ℝ in 0..1, f t)
        = ∫ t : ℝ in 0..1, Real.exp 1 * f t := by simp
    _ ≤ ∫ t : ℝ in 0..1, f t * Real.exp (Real.exp (x * t)) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact (hf.intervalIntegrable 0 1).const_mul (Real.exp 1)
      · have hg : Continuous fun t : ℝ => f t * Real.exp (Real.exp (x * t)) := by
          fun_prop
        exact hg.intervalIntegrable 0 1
      · intro t ht
        rw [mul_comm]
        exact hpoint t ht
