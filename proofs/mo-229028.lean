import OMAStatements.S_mo_229028

open Polynomial

-- Four consecutive unit coefficients meet every coefficient inequality.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229028.main) := by
  intro h
  let p : ℝ[X] := ∑ i ∈ Finset.range 4, X ^ i
  have coeff (k : ℕ) : p.coeff k = if k < 4 then 1 else 0 := by
    simp [p, coeff_X_pow]
  have bound := h p (by grind [coeff])
    (by
      intro k hk
      simp only [coeff]
      split_ifs <;> norm_num
      omega)
    0 1 le_rfl (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num [p, Finset.sum_range_succ, ← Real.sqrt_eq_rpow] at bound
