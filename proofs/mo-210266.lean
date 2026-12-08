import OMAStatements.S_mo_210266

open PowerSeries OMA.S_mo_210266
open scoped PowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  let term (j : ℕ) := coeff n
    (C (coeff (j+1) f / (j+1).factorial) * (X^j * ((derivative ℚ)^[j]) (g^(j+1))))
  have hterm (j : ℕ) : term j =
      if j < n then coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1))
      else 0 := by
    unfold term
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hj hlt
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel hj,
        ← Nat.add_descFactorial_eq_ascFactorial, Nat.sub_add_cancel hj,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
      push_cast
      field_simp
    · obtain rfl : n = j := by omega
      rw [coeff_iterate_derivative, Nat.sub_add_cancel le_rfl,
        coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast n.lt_succ_self)
          (le_order_pow_of_constantCoeff_eq_zero (n+1) hg))]
      simp
    · omega
    · exact mul_zero _
  change HasSum term (coeff n (krewerasOGF f g - C (coeff 0 f)))
  have hs : HasSum term (∑ j ∈ Finset.range n, term j) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by rw [hterm, if_neg (by simpa using hj)]
  convert hs using 1
  simp only [krewerasOGF, add_sub_cancel_left, coeff_mk]
  exact Finset.sum_congr rfl fun j hj => by rw [hterm, if_pos (Finset.mem_range.mp hj)]
