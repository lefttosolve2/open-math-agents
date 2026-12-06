import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

-- Step Erdos390.erdos_390.R1.H2.R1.H1: hypothesis H1 of reduction Erdos390.erdos_390.R1.H2.R1
-- Credit: @dreadloop

 theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro h
  let a : ℕ → ℝ := fun n =>
    ((Erdos390.f n : ℝ) - 2 * n) * Real.log n / (n : ℝ)
  have ha : (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) /
      ((n : ℝ) / Real.log n)) = a := by
    funext n
    simp only [a]
    exact div_div_eq_mul_div _ _ _
  rw [ha]
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN, hbound⟩ := h (m + 1) (Nat.succ_pos m)
  have key : ∀ j k : ℕ, N ≤ j → j ≤ k → dist (a j) (a k) < ε := by
    intro j k hj hjk
    have hmain := hbound j k hj hjk
    have hj0 : (j : ℝ) ≠ 0 := by
      exact_mod_cast (show j ≠ 0 by omega)
    have hk0 : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by omega)
    have hja : ((Erdos390.f j : ℝ) - 2 * j) * Real.log j = a j * j := by
      simp only [a]
      field_simp
    have hka : ((Erdos390.f k : ℝ) - 2 * k) * Real.log k = a k * k := by
      simp only [a]
      field_simp
    rw [hja, hka] at hmain
    have hjkpos : 0 < (j : ℝ) * k := mul_pos (by positivity) (by positivity)
    have hfactor : ((m + 1 : ℕ) : ℝ) * |a j * j * k - a k * k * j| =
        ((m + 1 : ℕ) : ℝ) * (j * k) * |a j - a k| := by
      rw [show a j * (j : ℝ) * k - a k * k * j = (j * k) * (a j - a k) by ring,
        abs_mul, abs_of_nonneg hjkpos.le]
      ring
    rw [hfactor] at hmain
    have habs' : ((m + 1 : ℕ) : ℝ) * |a j - a k| ≤ 1 := by
      apply (mul_le_mul_iff_right₀ hjkpos).mp
      calc
        (j : ℝ) * k * (((m + 1 : ℕ) : ℝ) * |a j - a k|) =
            ((m + 1 : ℕ) : ℝ) * (j * k) * |a j - a k| := by ring
        _ ≤ j * k := hmain
        _ = (j : ℝ) * k * 1 := by ring
    have habs : |a j - a k| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).2
      simpa [mul_comm] using habs'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt habs (by simpa using hm)
  refine ⟨N, ?_⟩
  intro j hj k hk
  rcases le_total j k with hjk | hkj
  · exact key j k hj hjk
  · rw [dist_comm]
    exact key k j hk hkj
