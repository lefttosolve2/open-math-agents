import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1

/-!
Proves that a natural-number bound `(m + 1) * #A' ≤ m * #A` gives the real bound
`#A' ≤ c * #A` with `c = m / (m + 1) < 1`, keeping the same `k` and the same `A'`:
cast the inequality to the reals and divide by `m + 1`.
-/

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  rintro ⟨m, k, h⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), ?_, k, fun A => ?_⟩
  · rw [div_lt_one hm]; linarith
  · obtain ⟨A', hA', hR⟩ := h A
    refine ⟨A', ?_, hR⟩
    have hc : ((m : ℝ) + 1) * (#A' : ℝ) ≤ (m : ℝ) * (#A : ℝ) := by exact_mod_cast hA'
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
