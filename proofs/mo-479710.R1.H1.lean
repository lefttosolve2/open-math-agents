import OMAReductions.R_mo_479710_R1

open Filter

theorem OMA.solution : OMA.R_mo_479710_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have hbd := hN n hn
  set s : ℕ := ∑ i ∈ Finset.range (n + 1), OMA.S_mo_479710.f i
  have hbdR : ((k : ℝ) + 1) * |2 * (s : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    have h1 : (((k : ℤ) + 1) * |2 * ((s : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| : ℝ) <
        ((2 * ((n : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hbd
    simpa [Int.cast_abs] using h1
  have hpos : (0 : ℝ) < (n : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have habs : 0 ≤ |2 * (s : ℝ) - (n : ℝ)| := abs_nonneg _
    nlinarith
  rw [Real.dist_eq]
  have heq : (s : ℝ) / (n : ℝ) - 1 / 2 = (2 * (s : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ)), div_lt_iff₀ (by positivity)]
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt1 : |2 * (s : ℝ) - (n : ℝ)| < (2 * (n : ℝ)) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hkpos]
    linarith
  have hlt2 : (2 * (n : ℝ)) / ((k : ℝ) + 1) < ε * (2 * (n : ℝ)) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_lt_mul_of_pos_right (by simpa [Nat.cast_add, Nat.cast_one] using hk) (by positivity)
  linarith
