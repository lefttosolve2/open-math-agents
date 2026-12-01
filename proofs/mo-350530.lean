import OMAStatements.S_mo_350530

/-!
# mo-350530: the LU factorization of a plane rotation

Entrywise: the product has entries `cos θ`, `sin θ`, `-tan θ cos θ = -sin θ` and
`-tan θ sin θ + 1 / cos θ = (1 - sin² θ) / cos θ = cos θ`.
-/

-- Problem: MathOverflow 350530 (LU decomposition of a plane rotation)
-- Credit: @SulkBash

theorem OMA.solution : type_of% @OMA.S_mo_350530.main := by
  intro θ hc
  have hs := Real.sin_sq_add_cos_sq θ
  rw [Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.tan_eq_sin_div_cos] <;> field_simp <;> nlinarith [hs]
