import OMAStatements.S_mo_456764

private theorem dvdOfResidues (d a : ℤ) (m n : ℕ) (hd : 0 < d)
    (h : ∀ r : ℤ, 0 ≤ r → r < d → d ∣ r ^ m * (r ^ n - 1)) :
    d ∣ a ^ m * (a ^ n - 1) := by
  have hr := Int.mod_modEq a d
  exact Int.modEq_zero_iff_dvd.mp
    (((hr.pow m).mul ((hr.pow n).sub Int.ModEq.rfl)).symm.trans
      (Int.modEq_zero_iff_dvd.mpr (h _ (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd))))

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hlo hhi a
  interval_cases k
  · have h12 : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) :=
      (show IsCoprime (3 : ℤ) 4 from ⟨-1, 1, by norm_num⟩).mul_dvd
        (dvdOfResidues 3 a 2 2 (by decide) (by intro r _ _; interval_cases r <;> decide))
        (dvdOfResidues 4 a 2 2 (by decide) (by intro r _ _; interval_cases r <;> decide))
    obtain ⟨m, hm⟩ := h12
    have hq : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    refine ⟨m, ?_⟩
    norm_num [bernoulli_two]
    rw [hq]
    ring
  · have h15 : (15 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) :=
      (show IsCoprime (3 : ℤ) 5 from ⟨2, -1, by norm_num⟩).mul_dvd
        (dvdOfResidues 3 a 3 4 (by decide) (by intro r _ _; interval_cases r <;> decide))
        (dvdOfResidues 5 a 3 4 (by decide) (by intro r _ _; interval_cases r <;> decide))
    have h120 : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) :=
      (show IsCoprime (15 : ℤ) 8 from ⟨-1, 2, by norm_num⟩).mul_dvd h15
        (dvdOfResidues 8 a 3 4 (by decide) (by intro r _ _; interval_cases r <;> decide))
    obtain ⟨m, hm⟩ := h120
    have hq : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * (m : ℚ) := by exact_mod_cast hm
    refine ⟨-m, ?_⟩
    norm_num [bernoulli]
    rw [hq]
    ring
