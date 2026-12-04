import OMAReductions.R_oeis_a087666_R1_H3_R1

open OMA.S_oeis_a087666

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  intro h
  obtain ⟨C, hC⟩ := h
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, ?_⟩
  intro n hn
  have hsqZ := hC n hn
  have hsqR : ((∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
    have hcast : ((((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 : ℤ) : ℝ) ≤
        (((C : ℤ) * (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hsqZ
    simpa [Int.cast_sum] using hcast
  have hrt := Real.sqrt_le_sqrt hsqR
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg C)] at hrt
  have hnn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  nlinarith
