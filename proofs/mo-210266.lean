import OMAStatements.S_mo_210266

open PowerSeries OMA.S_mo_210266
open scoped PowerSeries.WithPiTopology

private theorem coeff_pow_zero_of_lt (g : PowerSeries ℚ)
    (hg : constantCoeff g = 0) {n k : ℕ} (h : n < k) : coeff n (g ^ k) = 0 := by
  obtain ⟨p, rfl⟩ := X_dvd_iff.mpr hg
  rw [mul_pow, coeff_X_pow_mul', if_neg (Nat.not_le.mpr h)]

private theorem weighted_derivative_coeff (f g : PowerSeries ℚ) (n j : ℕ)
    (h : j ≤ n) :
    coeff n (C (coeff (j + 1) f / (j + 1).factorial) *
      (X ^ j * ((derivative ℚ)^[j]) (g ^ (j + 1)))) =
        coeff (j + 1) f * (n.choose j : ℚ) / (j + 1 : ℚ) * coeff n (g ^ (j + 1)) := by
  have hindex : n - j + j = n := Nat.sub_add_cancel h
  have hfactor := Nat.add_descFactorial_eq_ascFactorial (n - j) j
  rw [hindex, Nat.descFactorial_eq_factorial_mul_choose] at hfactor
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hs : (j : ℚ) + 1 ≠ 0 := by positivity
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos h, coeff_iterate_derivative, hindex,
    ← hfactor, Nat.factorial_succ]
  push_cast
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  let term : ℕ → PowerSeries ℚ := fun j =>
    C (coeff (j + 1) f / (j + 1).factorial) *
      (X ^ j * ((derivative ℚ)^[j]) (g ^ (j + 1)))
  change Filter.Tendsto (fun s : Finset ℕ => ∑ j ∈ s, term j) Filter.atTop
    (nhds (krewerasOGF f g - C (coeff 0 f)))
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  apply Filter.Tendsto.congr' (f₁ := fun _ : Finset ℕ =>
    coeff n (krewerasOGF f g - C (coeff 0 f))) _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (Finset.range n)] with s hs
  symm
  rw [map_sum, krewerasOGF, add_sub_cancel_left, coeff_mk]
  calc
    (∑ j ∈ s, coeff n (term j)) = ∑ j ∈ Finset.range n, coeff n (term j) := by
      symm
      apply Finset.sum_subset hs
      intro j _ hj
      have hnj : n ≤ j := Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
      by_cases h : j ≤ n
      · rw [weighted_derivative_coeff f g n j h,
          coeff_pow_zero_of_lt g hg (Nat.lt_succ_of_le hnj), mul_zero]
      · simp [term, coeff_C_mul, coeff_X_pow_mul', h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact weighted_derivative_coeff f g n j (Nat.le_of_lt (Finset.mem_range.mp hj))
