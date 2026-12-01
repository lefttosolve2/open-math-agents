import OMAStatements.S_mo_124923

/-!
# mo-124923: the product `∏ᵢ e₀(x · 0ⁱ)`

The `i = 0` factor is `e₀(x) = ∑ xⁿ = (1 - x)⁻¹` for `|x| < 1`. Every other factor is
`e₀(0) = ∑ 0ⁿ = 1`, so the product is `(1 - x)⁻¹` (`hasProd_single`).
-/

-- Problem: MathOverflow 124923
-- Credit: @SulkBash

open OMA.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : e0 0 = 1 := by
    unfold e0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  have hx' : e0 x = (1 - x)⁻¹ := by
    unfold e0
    exact tsum_geometric_of_abs_lt_one hx
  have key : HasProd (fun i : ℕ => e0 (x * (0 : ℝ) ^ i)) (e0 (x * (0 : ℝ) ^ 0)) := by
    apply hasProd_single 0
    intro i hi
    rw [zero_pow hi, mul_zero, h0]
  simpa [hx'] using key
