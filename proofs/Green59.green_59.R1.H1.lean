import OMAReductions.R_Green59_green_59_R1

open Filter

theorem OMA.solution : OMA.R_Green59_green_59_R1.H1 := by
  intro h ε hε
  obtain ⟨j', hj'⟩ := exists_nat_one_div_lt hε
  let j : ℕ := j' + 1
  have hj_pos : 0 < j := Nat.succ_pos j'
  have hj_real : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hj_lt : (1 : ℝ) / (j : ℝ) < ε := by simpa [j] using hj'
  filter_upwards [h j hj_pos, Filter.eventually_ge_atTop 1] with N hN hN1 n hn
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hN n hn
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hbound : ∀ p : ℕ, p ^ j ≤ N → (p : ℝ) ≤ (N : ℝ) ^ ε := fun p hp => by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hpow : (p : ℝ) ^ j ≤ (N : ℝ) := by exact_mod_cast hp
    have h1 : ((p : ℝ) ^ j) ^ ((j : ℝ)⁻¹) ≤ (N : ℝ) ^ ((j : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hp_nn j) hpow (inv_nonneg.mpr hj_real.le)
    have h2 : ((p : ℝ) ^ j) ^ ((j : ℝ)⁻¹) = (p : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_inv_cancel₀ hj_real.ne', Real.rpow_one]
    have h3 : (N : ℝ) ^ ((j : ℝ)⁻¹) ≤ (N : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [← one_div]; exact hj_lt.le)
    linarith
  exact ⟨a, b, ha, hb, hab, fun p hp => hbound p (hpa p hp), fun p hp => hbound p (hpb p hp)⟩
