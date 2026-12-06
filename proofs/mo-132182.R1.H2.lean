import OMAReductions.R_mo_132182_R1

/-!
Proof of `H2` for `mo-132182.R1`.
-/

theorem OMA.solution : OMA.R_mo_132182_R1.H2 := by
  rintro r ⟨hr0, hr⟩
  obtain ⟨i, j, k, hsq⟩ := hr 1 0 0
  unfold OMA.S_mo_132182.sqDist at hsq
  set a : ℤ := -i + j
  set b : ℤ := -i - j + k
  set c : ℤ := -k
  have heven : a + b + c = -2 * i := by ring
  have hne : a ≠ 1 ∨ b ≠ 0 ∨ c ≠ 0 := by omega
  have h1le : (1 : ℝ) ≤ (1 - (a : ℝ)) ^ 2 + (0 - (b : ℝ)) ^ 2 + (0 - (c : ℝ)) ^ 2 := by
    rcases hne with ha | hb | hc
    · have : (1 : ℝ) ≤ (1 - (a : ℝ)) ^ 2 := by
        have h : (1 - a : ℤ) ^ 2 ≥ 1 := by nlinarith
        exact_mod_cast h
      nlinarith [sq_nonneg (0 - (b : ℝ)), sq_nonneg (0 - (c : ℝ))]
    · have : (1 : ℝ) ≤ (0 - (b : ℝ)) ^ 2 := by
        have h : (-b : ℤ) ^ 2 ≥ 1 := by nlinarith
        exact_mod_cast h
      nlinarith [sq_nonneg (1 - (a : ℝ)), sq_nonneg (0 - (c : ℝ))]
    · have : (1 : ℝ) ≤ (0 - (c : ℝ)) ^ 2 := by
        have h : (-c : ℤ) ^ 2 ≥ 1 := by nlinarith
        exact_mod_cast h
      nlinarith [sq_nonneg (1 - (a : ℝ)), sq_nonneg (0 - (b : ℝ))]
  nlinarith
