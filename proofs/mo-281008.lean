import OMAStatements.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  rintro ⟨c, hc, hbound⟩
  -- Choose m : ℕ large enough that m ≥ 2 and c^2 * m > 32
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (32 / c ^ 2))
  have hm2 : 2 ≤ m := by
    have h1 : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have h2 : (2 : ℕ) < m := by exact_mod_cast h1
    omega
  have hm_big : 32 / c ^ 2 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let i0 : Fin m := ⟨0, by omega⟩
  let x : Fin m → ℝ := fun i => if i = i0 then 1 else 0
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i; dsimp only [x]; split_ifs <;> norm_num
  have hmean : OMA.S_mo_281008.sampleMean m 1 x = 1 / (m : ℝ) := by
    unfold OMA.S_mo_281008.sampleMean
    have hsum : ∑ i : Fin m, x i = 1 := by
      simp [x]
    rw [hsum]; simp
  let ε : ℝ := (m : ℝ) - 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have htail : OMA.S_mo_281008.sampleTail m 1 x ε = 1 / (m : ℝ) := by
    unfold OMA.S_mo_281008.sampleTail
    have hfilt : ((Finset.univ : Finset (Fin m)).powersetCard 1).filter
        (fun S => (1 + ε) * OMA.S_mo_281008.sampleMean m 1 x ≤ S.sum x) = {{i0}} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton, hmean, ε]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have hlhs : (1 + ((m : ℝ) - 1)) * (1 / (m : ℝ)) = 1 := by field_simp; ring
      rw [hlhs]
      constructor
      · rintro ⟨hcard, hsum⟩
        rw [Finset.card_eq_one] at hcard
        rcases hcard with ⟨j, rfl⟩
        simp only [Finset.sum_singleton, x] at hsum
        by_cases hj : j = i0
        · rw [hj]
        · rw [if_neg hj] at hsum; norm_num at hsum
      · rintro rfl
        simp [x]
    rw [hfilt, Finset.card_singleton, Nat.choose_one_right]
    simp
  have hineq := hbound m 1 x Nat.one_pos (by omega) hx ε hε_pos
  rw [htail, hmean] at hineq
  -- Let y = c * ε^2 * (1 / m) > 0; then exp(-y) = (exp y)⁻¹ ≤ 2 / y^2
  let y : ℝ := c * ε ^ 2 * (1 / (m : ℝ))
  have hy_lb : c * (m : ℝ) / 4 ≤ y := by
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hε_ge : (m : ℝ) / 2 ≤ ε := by dsimp only [ε]; linarith
    have hsq : ((m : ℝ) / 2) ^ 2 ≤ ε ^ 2 := by nlinarith
    have h1 : c * ((m : ℝ) / 2) ^ 2 * (1 / (m : ℝ)) ≤ c * ε ^ 2 * (1 / (m : ℝ)) := by
      have hpos : 0 ≤ c * (1 / (m : ℝ)) := by positivity
      nlinarith
    have h2 : c * ((m : ℝ) / 2) ^ 2 * (1 / (m : ℝ)) = c * (m : ℝ) / 4 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
      ring
    linarith
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_lb
  have hexp_ge : y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg (le_of_lt hy_pos) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith
  have hneg : -c * ε ^ 2 * (1 / (m : ℝ)) = -y := by dsimp only [y]; ring
  rw [hneg, Real.exp_neg] at hineq
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hprod_le : Real.exp y ≤ (m : ℝ) := by
    have h1 : (1 / (m : ℝ)) * Real.exp y ≤ (Real.exp y)⁻¹ * Real.exp y :=
      mul_le_mul_of_nonneg_right hineq (le_of_lt hexp_pos)
    rw [inv_mul_cancel₀ (ne_of_gt hexp_pos)] at h1
    have h2 : (1 / (m : ℝ)) * Real.exp y * (m : ℝ) ≤ 1 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hm_pos)
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have h3 : (1 / (m : ℝ)) * Real.exp y * (m : ℝ) = Real.exp y := by field_simp
    linarith
  have hy2_le : y ^ 2 / 2 ≤ (m : ℝ) := le_trans hexp_ge hprod_le
  have hcm_pos : 0 < c * (m : ℝ) / 4 := by positivity
  have hcm2 : (c * (m : ℝ) / 4) ^ 2 / 2 ≤ y ^ 2 / 2 := by nlinarith
  have hfinal : c ^ 2 * (m : ℝ) ^ 2 ≤ 32 * (m : ℝ) := by nlinarith
  have h32 : 32 < c ^ 2 * (m : ℝ) := by
    have hc2_pos : 0 < c ^ 2 := by positivity
    have h1 := mul_lt_mul_of_pos_left hm_big hc2_pos
    have hc2_ne : c ^ 2 ≠ 0 := ne_of_gt hc2_pos
    have h2 : c ^ 2 * (32 / c ^ 2) = 32 := by field_simp
    linarith
  nlinarith
