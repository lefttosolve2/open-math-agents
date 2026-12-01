import OMAStatements.S_mo_293064

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨j, rfl⟩ := hev
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : i + 1 + (i + 1) - 1 = 2 * i + 1 := by omega
  have e2 : i + 1 + (i + 1) - 2 = 2 * i := by omega
  rw [e1, e2]
  set P : ℕ := 2 ^ (2 * i) with hP
  have hpow : (2 : ℝ) ^ (2 * i + 1) = 2 * (P : ℝ) := by rw [pow_succ, hP]; push_cast; ring
  have hpowZ : (2 : ℤ) ^ (2 * i + 1) = 2 * (P : ℤ) := by rw [pow_succ, hP]; push_cast; ring
  have hpowZ' : (2 : ℤ) ^ (2 * i) = (P : ℤ) := by rw [hP]; push_cast; ring
  rw [hpow, hpowZ, hpowZ']
  push_cast
  set M : ℤ := (2 * i + 1) * P + i with hM
  have hfl : ⌊(2 * (P : ℝ) + 1) * ((i : ℝ) + 1 + ((i : ℝ) + 1) - 1) / 2⌋ = M := by
    rw [Int.floor_eq_iff]
    have : (2 * (P : ℝ) + 1) * ((i : ℝ) + 1 + ((i : ℝ) + 1) - 1) / 2 = (M : ℝ) + 1 / 2 := by
      rw [hM]; push_cast; ring
    rw [this]; constructor <;> linarith
  have hdiv : ((2 * (P : ℤ) + 1) * ((i : ℤ) + 1 + ((i : ℤ) + 1) - 1) - 1) / 2 = M := by
    rw [show (2 * (P : ℤ) + 1) * ((i : ℤ) + 1 + ((i : ℤ) + 1) - 1) - 1 = 2 * M by rw [hM]; ring]
    simp
  refine ⟨?_, by rw [hfl, hdiv], ?_⟩
  · apply Int.floor_le_floor
    have hP1 : (1 : ℝ) ≤ P := by rw [hP]; exact_mod_cast Nat.one_le_two_pow
    have hlog : (2 * (i : ℝ) + 1) ≤ Real.logb 2 (2 * (P : ℝ) + 1) := by
      have h2P : Real.logb 2 (2 * (P : ℝ)) = 2 * (i : ℝ) + 1 := by
        rw [← hpow, Real.logb_pow]; simp [Real.logb_self_eq_one]
      rw [← h2P]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
    have hpos : (0 : ℝ) ≤ 2 * (P : ℝ) + 1 := by positivity
    have : (i : ℝ) + 1 + ((i : ℝ) + 1) - 1 = 2 * (i : ℝ) + 1 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hlog hpos
    linarith
  · rw [hdiv, hM]
    have : ((i : ℤ) + 1 + ((i : ℤ) + 1) - 2) / 2 = i := by omega
    rw [this]; ring
