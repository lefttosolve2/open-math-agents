import OMAStatements.S_mo_333764

-- Credit: @Oceanswave
/-! Direct proof of `mo-333764`: polynomial parametric representations of `1` and `2` as sums of three cubes in `ℤ[X]`. -/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_333764.main := by
  rintro n (rfl | rfl)
  · refine ⟨9 * X ^ 4, 3 * X - 9 * X ^ 4, 1 - 9 * X ^ 3, ?_, by push_cast; ring⟩
    have h4 : 4 ≤ (9 * (X : ℤ[X]) ^ 4).natDegree := Polynomial.le_natDegree_of_ne_zero <| by
      rw [← Polynomial.C_ofNat 9, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    omega
  · refine ⟨1 + 6 * X ^ 3, 1 - 6 * X ^ 3, -6 * X ^ 2, ?_, by push_cast; ring⟩
    have h3 : 3 ≤ (1 + 6 * (X : ℤ[X]) ^ 3).natDegree := Polynomial.le_natDegree_of_ne_zero <| by
      rw [Polynomial.coeff_add, Polynomial.coeff_one, ← Polynomial.C_ofNat 6,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; norm_num
    omega
