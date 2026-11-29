import OMAStatements.S_mo_508744

open OMA.S_mo_508744

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508744.main) := by
  intro h
  have h1 := h 1 le_rfl
  have hempty : covered 1 (1 / 2) (1 / 2 - Real.sqrt 2 / 2) (Real.pi / 4) = ∅ := by
    ext ⟨a, b⟩
    simp only [covered, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v₁, hv₁, v₂, hv₂, ha, hb⟩
    simp only [Set.mem_Icc, Nat.cast_one] at hv₁ hv₂
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four] at ha hb
    have hs_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have hs_lt : Real.sqrt 2 / 2 < 1 := by
      have : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    have hsum_eq : (a : ℝ) + (b : ℝ) - 1 = (2 * v₁ - 1) * (Real.sqrt 2 / 2) := by
      linarith
    have hdiff_eq : (b : ℝ) - (a : ℝ) = (2 * v₂ - 1) * (Real.sqrt 2 / 2) := by
      linarith
    have hv₁_lo : -1 ≤ 2 * v₁ - 1 := by linarith [hv₁.1]
    have hv₁_hi : 2 * v₁ - 1 ≤ 1 := by linarith [hv₁.2]
    have hv₂_lo : -1 ≤ 2 * v₂ - 1 := by linarith [hv₂.1]
    have hv₂_hi : 2 * v₂ - 1 ≤ 1 := by linarith [hv₂.2]
    have hsum_gt : (-1 : ℝ) < (a : ℝ) + (b : ℝ) - 1 := by nlinarith
    have hsum_lt : (a : ℝ) + (b : ℝ) - 1 < 1 := by nlinarith
    have hdiff_gt : (-1 : ℝ) < (b : ℝ) - (a : ℝ) := by nlinarith
    have hdiff_lt : (b : ℝ) - (a : ℝ) < 1 := by nlinarith
    have h1_gt : (-1 : ℤ) < a + b - 1 := by exact_mod_cast hsum_gt
    have h1_lt : a + b - 1 < 1 := by exact_mod_cast hsum_lt
    have h2_gt : (-1 : ℤ) < b - a := by exact_mod_cast hdiff_gt
    have h2_lt : b - a < 1 := by exact_mod_cast hdiff_lt
    omega
  have hmem : (0 : ℕ) ∈ {k : ℕ | ∃ c₁ c₂ θ : ℝ, (covered 1 c₁ c₂ θ).ncard = k} := by
    exact ⟨1 / 2, 1 / 2 - Real.sqrt 2 / 2, Real.pi / 4, by rw [hempty]; simp⟩
  rw [h1] at hmem
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_singleton_iff] at hmem
  omega
