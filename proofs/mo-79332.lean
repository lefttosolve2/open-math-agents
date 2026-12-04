import OMAStatements.S_mo_79332

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro n
    have h : Continuous (fun h : ℝ => (Real.sinc ((n:ℝ)*h) : ℂ) * x n) := by fun_prop
    simpa using (h.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · apply Eventually.of_forall
    intro h n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)
