import OMAReductions.R_mse_5100758_R1_H2_R1

open Real

theorem OMA.solution : OMA.R_mse_5100758_R1_H2_R1.H2 := by
  intro B n hn2 hBn m hm
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmul : |(n : ℝ) ^ (n + 1) / (2 * π) - ((n : ℤ) * m : ℝ)| ≤ (B : ℝ) := by
    have heq : (n : ℝ) ^ (n + 1) / (2 * π) - ((n : ℤ) * m : ℝ) =
        (n : ℝ) * ((n : ℝ) ^ n / (2 * π) - (m : ℝ)) := by
      rw [pow_succ']
      push_cast
      ring
    rw [heq, abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |(n : ℝ) ^ n / (2 * π) - (m : ℝ)|
        ≤ (n : ℝ) * ((B : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hm hn_pos.le
      _ = (B : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  rw [abs_le] at hmul
  set x : ℝ := (n : ℝ) ^ (n + 1) / (2 * π)
  have hlo : (n : ℤ) * m - (B : ℤ) ≤ ⌊x⌋ := by
    apply Int.le_floor.2
    push_cast at hmul ⊢
    linarith
  have hhi : ⌊x⌋ ≤ (n : ℤ) * m + (B : ℤ) := by
    have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    have hlt : (⌊x⌋ : ℝ) ≤ (((n : ℤ) * m + (B : ℤ) : ℤ) : ℝ) := by
      push_cast at hmul ⊢; linarith
    exact Int.cast_le.1 hlt
  set r : ℤ := ⌊x⌋ - (n : ℤ) * m
  have hr_eq : ⌊x⌋ = r + (n : ℤ) * m := by omega
  have hmod : ⌊x⌋ % (n : ℤ) = r % (n : ℤ) := by
    rw [hr_eq, Int.add_mul_emod_self_left]
  rw [hmod]
  by_cases hr0 : 0 ≤ r
  · have hrmod : r % (n : ℤ) = r := Int.emod_eq_of_lt hr0 (by omega)
    rw [hrmod]
    exact min_le_of_left_le (by omega)
  · have hrn0 : 0 ≤ r + (n : ℤ) := by omega
    have hrnlt : r + (n : ℤ) < (n : ℤ) := by omega
    have hrmod : r % (n : ℤ) = r + (n : ℤ) := by
      rw [← Int.add_emod_right r (n : ℤ), Int.emod_eq_of_lt hrn0 hrnlt]
    rw [hrmod]
    exact min_le_of_right_le (by omega)
