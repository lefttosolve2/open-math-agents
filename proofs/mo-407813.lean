import OMAStatements.S_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc : ∀ y, Real.cosh y ≠ 0 := fun y => (Real.cosh_pos y).ne'
  have htanh : ∀ y, HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
    intro y
    have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (hc y)
    have hf : Real.tanh = fun z => Real.sinh z / Real.cosh z :=
      funext fun z => Real.tanh_eq_sinh_div_cosh z
    rw [Real.tanh_eq_sinh_div_cosh y, hf]
    refine h.congr_deriv ?_
    rw [div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (hc y))]
    ring
  refine ⟨htanh x, ?_⟩
  exact (((htanh x).pow 2).const_sub 1).congr_deriv (by norm_num <;> ring)
