import OMAReductions.R_Green59_green_59_R1

-- Step Green59.green_59.R1.H1: bridge from p^j ≤ N (all j) to N^ε-smoothness.

open Filter

theorem OMA.solution : OMA.R_Green59_green_59_R1.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hjpos : 0 < j := by
    have : (0 : ℝ) < j := lt_trans (by positivity) hj
    exact_mod_cast this
  have hjr : (0 : ℝ) < j := by exact_mod_cast hjpos
  have hinv : 1 / (j : ℝ) ≤ ε := by
    rw [div_le_iff₀ hjr]
    rw [div_lt_iff₀ hε] at hj
    linarith
  filter_upwards [h j hjpos, eventually_ge_atTop 1] with N hN hN1 n hn
  obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := hN n hn
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have bound : ∀ p : ℕ, p ^ j ≤ N → (p : ℝ) ≤ (N : ℝ) ^ ε := by
    intro p hp
    have hpr : ((p : ℝ) ^ j) ≤ (N : ℝ) := by exact_mod_cast hp
    have h1 : (p : ℝ) = ((p : ℝ) ^ j) ^ (1 / (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      rw [mul_one_div_cancel hjr.ne', Real.rpow_one]
    calc (p : ℝ) = ((p : ℝ) ^ j) ^ (1 / (j : ℝ)) := h1
      _ ≤ (N : ℝ) ^ (1 / (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpr (by positivity)
      _ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1r hinv
  exact ⟨a, b, ha, hb, hab, fun p hp => bound p (hpa p hp), fun p hp => bound p (hpb p hp)⟩
