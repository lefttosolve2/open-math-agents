import OMAStatements.S_mo_286515

open OMA.S_mo_286515

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hcont : ContinuousOn (F k) (Set.Icc (1 : ℝ) 2) := by
      unfold F
      fun_prop
    have h1 : F k 1 < 0 := by unfold F; norm_num
    have h2 : 0 < F k 2 := by
      unfold F
      have : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by rw [pow_succ']
      linarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (F k 1) (F k 2) := ⟨h1, h2⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hfx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
    exact ⟨x, hx1, hx2, hfx⟩
  · have hcont : ContinuousOn (G k) (Set.Icc (1 : ℝ) 2) := by
      unfold G
      fun_prop
    have h1 : G k 1 < 0 := by unfold G; norm_num
    have h2 : 0 < G k 2 := by
      unfold G
      have hpow1 : (2 : ℝ) ^ (k + 4) = 2 * (2 : ℝ) ^ (k + 3) := by rw [pow_succ']
      have hpow2 : (1 : ℝ) < (2 : ℝ) ^ (k + 2) := by
        have : (1 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
        exact lt_of_lt_of_le this (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith
    have hmem : (0 : ℝ) ∈ Set.Ioo (G k 1) (G k 2) := ⟨h1, h2⟩
    obtain ⟨x, ⟨hx1, hx2⟩, hgx⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
    exact ⟨x, hx1, hx2, hgx⟩
