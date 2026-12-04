import OMAStatements.S_mse_5011086

private theorem power_four_form (j : ℕ) : ∃ m : ℕ, 4^j = 3*m + 1 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨4*m + 1, ?_⟩
    rw [pow_succ, hm]
    ring

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    set j := k / 2
    have hpow : (2 : ℕ)^(2*j) = 4^j := by rw [pow_mul]; norm_num
    have hr : k = 2*j ∨ k = 2*j + 1 := by dsimp [j]; omega
    obtain ⟨m, hm⟩ := power_four_form j
    rcases hr with h | h
    · rw [h, hpow] at hk
      refine ⟨j, ?_, by omega⟩
      by_contra! hj
      interval_cases j <;> norm_num at hk <;> omega
    · rw [h, pow_succ, hpow, hm] at hk
      omega
  · rintro ⟨j, _, hj⟩
    obtain ⟨m, hm⟩ := power_four_form j
    refine ⟨2*j, ?_⟩
    rw [pow_mul]
    norm_num
    omega