import OMAStatements.S_mo_58182
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M h
  have e : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = Complex.exp c ^ k := fun k => by
    rw [← Complex.exp_nat_mul]
  simp_rw [e]
  exact geom_sum_Ico h (by omega)
