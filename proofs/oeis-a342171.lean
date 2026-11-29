import OMAStatements.S_oeis_a342171

theorem OMA.solution : type_of% @OMA.S_oeis_a342171.main := by
  intro k h
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  unfold OMA.S_oeis_a342171.sec OMA.S_oeis_a342171.csc at h
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  rw [div_mul_div_comm, one_mul] at h
  have hc : 0 < Real.cos (k:ℝ) * Real.sin (k:ℝ) := by
    by_contra hneg
    have h1 : 1 / (Real.cos (k:ℝ) * Real.sin (k:ℝ)) ≤ 0 := one_div_nonpos.mpr (not_lt.mp hneg)
    linarith
  have hkc : (k:ℝ) * (Real.cos (k:ℝ) * Real.sin (k:ℝ)) < 1 := (lt_div_iff₀ hc).mp h
  have hkpos : (0:ℝ) < (k:ℝ) := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp at hc
    · exact_mod_cast h0
  have hs2 : Real.sin (2 * (k:ℝ)) = 2 * (Real.cos (k:ℝ) * Real.sin (k:ℝ)) := by
    rw [Real.sin_two_mul]; ring
  have hsp : 0 < Real.sin (2 * (k:ℝ)) := by rw [hs2]; linarith
  have hsl : Real.sin (2 * (k:ℝ)) < 2 * (1 / (k:ℝ)) := by
    rw [hs2]
    have : Real.cos (k:ℝ) * Real.sin (k:ℝ) < 1 / (k:ℝ) := by
      rw [lt_div_iff₀ hkpos]; linarith
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊2 * (k:ℝ) / Real.pi⌋ := ⟨_, rfl⟩
  have hj1 : (j:ℝ) ≤ 2 * (k:ℝ) / Real.pi := by rw [hj]; exact Int.floor_le _
  have hj2 : 2 * (k:ℝ) / Real.pi < j + 1 := by rw [hj]; exact Int.lt_floor_add_one _
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * (k:ℝ) - j * Real.pi := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by
    have := (le_div_iff₀ hpi).mp hj1
    linarith
  have hdpi : d < Real.pi := by
    have := (div_lt_iff₀ hpi).mp hj2
    linarith
  have hth : 2 * (k:ℝ) = d + j * Real.pi := by rw [hd]; ring
  have hsin : Real.sin (2 * (k:ℝ)) = (-1) ^ j * Real.sin d := by
    rw [hth, Real.sin_add_int_mul_pi]
  have hsd0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdpi.le
  rcases Int.even_or_odd j with hev | hodd
  · rw [hev.neg_one_zpow, one_mul] at hsin
    obtain ⟨m, hm⟩ := hev
    have hdpos : 0 < d := by
      rcases hd0.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1, Real.sin_zero] at hsin
        linarith
    have hjm : (j:ℝ) = 2 * (m:ℝ) := by rw [hm]; push_cast; ring
    have e : 2 * (k:ℝ) / Real.pi = d / Real.pi + 2 * (m:ℝ) := by
      rw [hth, hjm]; field_simp
    refine ⟨m, ?_⟩
    rcases le_or_gt d (Real.pi / 2) with hle | hgt
    · left
      have hJ : 2 / Real.pi * d ≤ Real.sin d := Real.mul_le_sin hd0 hle
      have h2 : 2 / Real.pi * d = 2 * (d / Real.pi) := by ring
      have hq : 0 < d / Real.pi := div_pos hdpos hpi
      constructor
      · rw [e]; linarith
      · rw [e]; linarith
    · right
      have hd' : 0 ≤ Real.pi - d := by linarith
      have hle' : Real.pi - d ≤ Real.pi / 2 := by linarith
      have hJ : 2 / Real.pi * (Real.pi - d) ≤ Real.sin (Real.pi - d) := Real.mul_le_sin hd' hle'
      rw [Real.sin_pi_sub] at hJ
      have h2 : 2 / Real.pi * (Real.pi - d) = 2 * (1 - d / Real.pi) := by field_simp
      have hq : d / Real.pi < 1 := (div_lt_one hpi).mpr hdpi
      constructor
      · rw [e]; linarith
      · rw [e]; linarith
  · rw [hodd.neg_one_zpow] at hsin
    linarith
