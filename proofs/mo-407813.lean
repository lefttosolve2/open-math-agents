import OMAStatements.S_mo_407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have he : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]
    field_simp [hc] <;> ring
  have h₁ : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    rw [← he, show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    exact h
  refine ⟨h₁, ?_⟩
  have h₂ : HasDerivAt (fun y => 1 - Real.tanh y * Real.tanh y)
      (-((1 - Real.tanh x ^ 2) * Real.tanh x + Real.tanh x * (1 - Real.tanh x ^ 2))) x :=
    (h₁.mul h₁).const_sub 1
  have he' : -((1 - Real.tanh x ^ 2) * Real.tanh x + Real.tanh x * (1 - Real.tanh x ^ 2)) =
      -(2 * Real.tanh x * (1 - Real.tanh x ^ 2)) := by ring
  rw [he'] at h₂
  simpa only [Pi.mul_apply, pow_two] using h₂
