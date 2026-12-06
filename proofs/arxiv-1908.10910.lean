import OMAStatements.S_arxiv_1908_10910

open OMA.S_arxiv_1908_10910

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hs_lo hs_hi
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have h1s_ne : 1 - s ^ 2 ≠ 0 := ne_of_gt h1s
  have hsq_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have hsq_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have hsq2 : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (le_of_lt h1s)
  have hderiv_in : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
    have h1 := hasDerivAt_const s (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have h12 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - 2 * s) s := h1.sub h2
    rwa [zero_sub, ← neg_mul] at h12
  have hderiv_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
      ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s :=
    hderiv_in.sqrt h1s_ne
  have hderiv_Q : HasDerivAt (sprayQ p q)
      (p * ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) + q) s := by
    have h1 : HasDerivAt (fun x => p * Real.sqrt (1 - x ^ 2))
        (p * ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2)))) s :=
      hderiv_sqrt.const_mul p
    have h2 : HasDerivAt (fun x => q * x) q s := by
      simpa using (hasDerivAt_id s).const_mul q
    change HasDerivAt (fun x => p * Real.sqrt (1 - x ^ 2) + q * x) _ s
    exact h1.add h2
  have hderiv_val : deriv (sprayQ p q) s = -p * s / Real.sqrt (1 - s ^ 2) + q := by
    rw [hderiv_Q.deriv]
    field_simp
  have hnum : sprayQ p q s - s * deriv (sprayQ p q) s = p / Real.sqrt (1 - s ^ 2) := by
    dsimp [sprayQ]
    rw [hderiv_val]
    field_simp
    linear_combination p * hsq2
  have hden : 1 + s * sprayQ p q s + (1 - s ^ 2) * deriv (sprayQ p q) s = 1 + q := by
    dsimp [sprayQ]
    rw [hderiv_val]
    field_simp
    linear_combination (p * s) * hsq2
  refine ⟨?_, ?_⟩
  · rw [sprayTheta, hnum, hden]
    field_simp
  · rw [hnum, hderiv_val]
    field_simp
