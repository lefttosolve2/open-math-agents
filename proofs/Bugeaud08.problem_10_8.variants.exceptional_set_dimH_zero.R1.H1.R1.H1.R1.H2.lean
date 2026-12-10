import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1

/-! Extend an eventual cardinality bound for dyadic covers to every scale. -/

-- Credit: @para1lel

theorem OMA.solution : OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1_H1_R1.H2 := by
  intro A hA hlarge ε hε
  obtain ⟨C, N, hcover⟩ := hlarge ε hε
  refine ⟨max C ((2 : ℝ) ^ N + 1), fun n => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨J, hJ, hinterval⟩ := hcover n hn
    exact ⟨J, hJ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), hinterval⟩
  · refine ⟨Finset.Icc (0 : ℤ) (2 ^ n), ?_, ?_⟩
    · have hpow : (2 : ℝ) ^ n ≤ 2 ^ N :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      have hcard : ((Finset.Icc (0 : ℤ) (2 ^ n)).card : ℝ) = 2 ^ n + 1 := by
        rw [Int.card_Icc, sub_zero]
        norm_cast
      have he : 1 ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hmax : 0 ≤ max C ((2 : ℝ) ^ N + 1) :=
        le_trans (by positivity) (le_max_right _ _)
      calc
        _ = (2 : ℝ) ^ n + 1 := hcard
        _ ≤ (2 : ℝ) ^ N + 1 := add_le_add hpow le_rfl
        _ ≤ max C ((2 : ℝ) ^ N + 1) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right hmax he
    · intro ξ hξ
      obtain ⟨hξ₀, hξ₁⟩ := hA hξ
      have hpos : (0 : ℝ) < 2 ^ n := by positivity
      refine ⟨⌊ξ * (2 : ℝ) ^ n⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Int.floor_nonneg.mpr (mul_nonneg hξ₀ hpos.le)
      · have hle : ξ * (2 : ℝ) ^ n ≤ ((2 ^ n : ℤ) : ℝ) := by
          push_cast
          exact mul_le_of_le_one_left hpos.le hξ₁
        simpa only [Int.floor_intCast] using Int.floor_mono hle
      · exact (div_le_iff₀ hpos).mpr (Int.floor_le _)
      · exact (le_div_iff₀ hpos).mpr (Int.lt_floor_add_one _).le
