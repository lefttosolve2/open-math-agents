import OMAStatements.S_mo_314180

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf_cont, hf_eq⟩
  have hcont : ContinuousAt f 0 := hf_cont.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont 1 zero_lt_one
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (1:ℝ)/δ < n ∧ |f 0| + 1 < n := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max ((1:ℝ)/δ) (|f 0| + 1))
    exact ⟨N, lt_of_le_of_lt (le_max_left _ _) hN, lt_of_le_of_lt (le_max_right _ _) hN⟩
  have hn_pos : (0:ℝ) < (n:ℝ) := by
    have h : 0 < (1:ℝ)/δ := by positivity
    linarith
  have hn_ne : (n:ℤ) ≠ 0 := by
    intro h
    have h1 : (n:ℝ) = 0 := by exact_mod_cast h
    linarith
  have hcop : IsCoprime (n:ℤ) 1 := isCoprime_one_right
  have heq : f (1/(n:ℝ)) = Real.sqrt ((n:ℝ)^2 + (1:ℝ)^2) := by
    have h1 := hf_eq (n:ℤ) 1 hn_ne hcop
    have h2 : ((1:ℤ):ℝ)/((n:ℤ):ℝ) = 1/(n:ℝ) := by push_cast; ring
    have h3 : ((n:ℤ):ℝ)^2 + ((1:ℤ):ℝ)^2 = (n:ℝ)^2 + (1:ℝ)^2 := by push_cast; ring
    rw [h2, h3] at h1
    exact h1
  have hdist : dist ((1:ℝ)/(n:ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0:ℝ) < 1/(n:ℝ))]
    have h1 : 1 < (n:ℝ) * δ := by rwa [div_lt_iff₀ hδ_pos] at hn1
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hcont1 : dist (f (1/(n:ℝ))) (f 0) < 1 := hδ hdist
  rw [Real.dist_eq, heq] at hcont1
  have hsqrt_ge : (n:ℝ) ≤ Real.sqrt ((n:ℝ)^2 + (1:ℝ)^2) := by
    have h2 : Real.sqrt ((n:ℝ)^2) ≤ Real.sqrt ((n:ℝ)^2 + (1:ℝ)^2) := by
      apply Real.sqrt_le_sqrt; nlinarith
    have h3 : Real.sqrt ((n:ℝ)^2) = (n:ℝ) := Real.sqrt_sq (le_of_lt hn_pos)
    linarith
  obtain ⟨_, h2⟩ := abs_lt.mp hcont1
  linarith [le_abs_self (f 0)]
