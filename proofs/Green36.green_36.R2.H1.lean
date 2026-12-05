import OMAReductions.R_Green36_green_36_R2

open Filter

private lemma rpow_lower_of_nat_pow {n j X : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hj : 0 < j)
    (h1j : (1 : ℝ) / (j : ℝ) ≤ ε) (h : n ^ (2 * j) ≤ X ^ j * n) :
    (n : ℝ) ^ (2 - ε) ≤ (X : ℝ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hnat : n ^ (2 * j - 1) ≤ X ^ j := by
    have hsplit : n ^ (2 * j) = n ^ (2 * j - 1) * n := by
      have : 2 * j = (2 * j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    rw [hsplit] at h
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have hreal : (n : ℝ) ^ (2 * j - 1) ≤ (X : ℝ) ^ j := by exact_mod_cast hnat
  have hexp : 2 - ε ≤ ((2 * j - 1 : ℕ) : ℝ) / (j : ℝ) := by
    have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * j), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, sub_div, mul_div_cancel_right₀ (2 : ℝ) hj_pos.ne']
    linarith
  have h1 : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (((2 * j - 1 : ℕ) : ℝ) / (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
  have h2 : (n : ℝ) ^ (((2 * j - 1 : ℕ) : ℝ) / (j : ℝ)) = ((n : ℝ) ^ (2 * j - 1)) ^ ((j : ℝ)⁻¹) := by
    rw [div_eq_mul_inv, Real.rpow_mul hn_nn, Real.rpow_natCast]
  have h3 : ((n : ℝ) ^ (2 * j - 1)) ^ ((j : ℝ)⁻¹) ≤ ((X : ℝ) ^ j) ^ ((j : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hn_nn _) hreal (inv_nonneg.mpr hj_pos.le)
  have h4 : ((X : ℝ) ^ j) ^ ((j : ℝ)⁻¹) = (X : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn, mul_inv_cancel₀ hj_pos.ne', Real.rpow_one]
  linarith

private lemma rpow_upper_of_nat_pow {n j X : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hj : 0 < j)
    (h1j : (1 : ℝ) / (j : ℝ) ≤ ε) (h : X ^ j ≤ n ^ (2 * j + 1)) :
    (X : ℝ) ≤ (n : ℝ) ^ (2 + ε) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hreal : (X : ℝ) ^ j ≤ (n : ℝ) ^ (2 * j + 1) := by exact_mod_cast h
  have hexp : ((2 * j + 1 : ℕ) : ℝ) / (j : ℝ) ≤ 2 + ε := by
    push_cast
    rw [add_div, mul_div_cancel_right₀ (2 : ℝ) hj_pos.ne']
    linarith
  have h1 : (X : ℝ) = ((X : ℝ) ^ j) ^ ((j : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_nn, mul_inv_cancel₀ hj_pos.ne', Real.rpow_one]
  have h2 : ((X : ℝ) ^ j) ^ ((j : ℝ)⁻¹) ≤ ((n : ℝ) ^ (2 * j + 1)) ^ ((j : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg hX_nn _) hreal (inv_nonneg.mpr hj_pos.le)
  have h3 : ((n : ℝ) ^ (2 * j + 1)) ^ ((j : ℝ)⁻¹) = (n : ℝ) ^ (((2 * j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
    rw [div_eq_mul_inv, Real.rpow_mul hn_nn, Real.rpow_natCast]
  have h4 : (n : ℝ) ^ (((2 * j + 1 : ℕ) : ℝ) / (j : ℝ)) ≤ (n : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp
  linarith

theorem OMA.solution : OMA.R_Green36_green_36_R2.H1 := by
  intro h ε hε
  obtain ⟨j', hj'⟩ := exists_nat_one_div_lt hε
  let j : ℕ := j' + 1
  have hj_pos : 0 < j := Nat.succ_pos j'
  have h1j : (1 : ℝ) / (j : ℝ) ≤ ε := le_of_lt (by simpa [j] using hj')
  refine ((h j hj_pos).and_eventually (Filter.eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ => ?_
  obtain ⟨H, inst1, inst2, A, B, hHlo, hHhi, hAB, hprop⟩ := hn
  refine ⟨H, inst1, inst2, A, B, ?_, ?_, ?_, hprop⟩
  · exact rpow_lower_of_nat_pow hn1 hj_pos h1j hHlo
  · exact rpow_upper_of_nat_pow hn1 hj_pos h1j hHhi
  · intro i
    have hi := rpow_lower_of_nat_pow hn1 hj_pos h1j (hAB i)
    simpa [Nat.cast_mul] using hi
