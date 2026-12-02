import OMAStatements.S_mo_201564

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - M) / (x - 1))
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have h1 : 1 + ((n + 1 : ℕ) : ℝ) * (x - 1) ≤ (1 + (x - 1)) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x - 1) (n + 1)
  have h2 : 1 + (x - 1) = x := by ring
  rw [h2] at h1
  have h3 : 1 - M < (n : ℝ) * (x - 1) := (div_lt_iff₀ (by linarith : (0 : ℝ) < x - 1)).mp hn
  have h4 : (n : ℝ) * (x - 1) < ((n + 1 : ℕ) : ℝ) * (x - 1) := by
    push_cast
    nlinarith
  simp only [pow_zero]
  linarith
