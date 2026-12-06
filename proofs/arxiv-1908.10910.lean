import OMAStatements.S_arxiv_1908_10910

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_10910.main := by
  intro p q s hp hq hs1 hs2
  have h1s : 0 < 1 - s ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have hr_ne : Real.sqrt (1 - s ^ 2) ≠ 0 := hr_pos.ne'
  have hr_sq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s.le
  have hderiv : deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s =
      -(p * s / Real.sqrt (1 - s ^ 2)) + q := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * s)) s := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s)
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (0 - 2 * s) s :=
        (hasDerivAt_const s (1 : ℝ)).sub hsq
      rwa [zero_sub] at h1
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
        (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s :=
      hsub.sqrt h1s.ne'
    have hmul : HasDerivAt (fun t : ℝ => p * Real.sqrt (1 - t ^ 2))
        (p * (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2)))) s :=
      hsqrt.const_mul p
    have hlin : HasDerivAt (fun t : ℝ => q * t) q s := by
      simpa using (hasDerivAt_id s).const_mul q
    have hQ : HasDerivAt (OMA.S_arxiv_1908_10910.sprayQ p q)
        (p * (-(2 * s) / (2 * Real.sqrt (1 - s ^ 2))) + q) s :=
      hmul.add hlin
    rw [hQ.deriv]
    field_simp [hr_ne]
  have hnum : OMA.S_arxiv_1908_10910.sprayQ p q s - s * deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s =
      p / Real.sqrt (1 - s ^ 2) := by
    rw [OMA.S_arxiv_1908_10910.sprayQ, hderiv]
    field_simp [hr_ne]
    linear_combination p * hr_sq
  have hden : 1 + s * OMA.S_arxiv_1908_10910.sprayQ p q s +
      (1 - s ^ 2) * deriv (OMA.S_arxiv_1908_10910.sprayQ p q) s = 1 + q := by
    rw [OMA.S_arxiv_1908_10910.sprayQ, hderiv]
    field_simp [hr_ne]
    linear_combination p * s * hr_sq
  refine ⟨?_, ?_⟩
  · rw [OMA.S_arxiv_1908_10910.sprayTheta, hnum, hden]
    field_simp [hr_ne, hq]
  · rw [hnum, hderiv]
    field_simp [hr_ne, hp]
