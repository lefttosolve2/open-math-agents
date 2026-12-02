import OMAStatements.S_mo_415792

open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_415792.main := by
  have h := (IsEquivalent.refl (l := atTop)
    (u := fun n : ℕ => (n : ℝ) ^ (n - 2))).div Stirling.factorial_isEquivalent_stirling
  refine h.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : (n - 2 : ℕ) + 2 = n := by omega
  have hncast : 0 ≤ (n : ℝ) := hnpos.le
  calc
    (n : ℝ) ^ (n - 2) / (Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n) =
        Real.exp n / (Real.sqrt (2 * n * Real.pi) * (n : ℝ) ^ (2 : ℕ)) := by
      rw [div_pow, ← Real.exp_nat_mul, mul_one]
      have hp : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ (2 : ℕ) := by
        rw [← pow_add, hsub]
      rw [hp]
      field_simp [show (n : ℝ) ≠ 0 from hnpos.ne', show Real.sqrt (2 * n * Real.pi) ≠ 0 by positivity]
      <;> ring
    _ = 1 / Real.sqrt (2 * Real.pi) * Real.exp n * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [show 2 * (n : ℝ) * Real.pi = (2 * Real.pi) * n by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
      rw [show (-(5 / 2 : ℝ)) = -(1 / 2 : ℝ) - (2 : ℕ) by norm_num,
        Real.rpow_sub_natCast hnpos.ne', Real.rpow_neg hncast, ← Real.sqrt_eq_rpow]
      ring
