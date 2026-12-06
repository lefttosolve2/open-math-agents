import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

/-!
Proof of `OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1`.
-/

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h M _ χ hχ
  let f : ℝ → ℝ := fun T => (ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)
  let g : ℝ → ℝ := fun T => (ZetaZeros.Nd (DirichletCharacter.LFunction χ) T (2 * T) : ℝ)
  let o : ℝ → ℝ := fun T => if f T = 0 then 0 else max 0 (1 - g T / f T)
  have hf_nonneg : ∀ T, 0 ≤ f T := fun T => Nat.cast_nonneg _
  have hg_nonneg : ∀ T, 0 ≤ g T := fun T => Nat.cast_nonneg _
  have ho_nonneg : ∀ T, 0 ≤ o T := by
    intro T
    dsimp only [o]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / c)
    have hk_pos : 0 < k := by
      have h0 : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos one_pos hc) hk_gt
      exact_mod_cast h0
    have hk1 : 1 ≤ k := hk_pos
    have hkinv : (1 : ℝ) / (k : ℝ) ≤ c := by
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      rw [div_le_iff₀ hk_pos_r]
      have h1 : 1 < c * (k : ℝ) := by
        have := (div_lt_iff₀ hc).mp hk_gt
        linarith
      linarith
    obtain ⟨T₀, hT₀⟩ := h M χ hχ k hk1
    rw [Filter.eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    have hnorm_o : ‖o T‖ = o T := by
      rw [Real.norm_eq_abs, abs_of_nonneg (ho_nonneg T)]
    have hnorm_1 : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [hnorm_o, hnorm_1, mul_one]
    dsimp only [o]
    split_ifs with hf0
    · exact le_of_lt hc
    · have hf_pos : 0 < f T := lt_of_le_of_ne (hf_nonneg T) (Ne.symm hf0)
      apply max_le (le_of_lt hc)
      have hnat := hT₀ T hT
      have hreal : ((k - 1 : ℕ) : ℝ) * f T ≤ (k : ℝ) * g T := by
        dsimp only [f, g]
        exact_mod_cast hnat
      rw [Nat.cast_sub hk1, Nat.cast_one] at hreal
      have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
      have hsub : 1 - g T / f T ≤ 1 / (k : ℝ) := by
        have h1 : (k : ℝ) * f T - f T ≤ (k : ℝ) * g T := by linarith
        have h2 : (k : ℝ) * (f T - g T) ≤ f T := by linarith
        have h3 : (f T - g T) / f T ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ hf_pos hk_pos_r]
          linarith
        have h4 : (f T - g T) / f T = 1 - g T / f T := by
          rw [sub_div, div_self hf0]
        linarith
      exact le_trans hsub hkinv
  · intro T _
    dsimp only [o]
    split_ifs with hf0
    · change (1 - 0) * f T ≤ g T
      rw [hf0, mul_zero]
      exact hg_nonneg T
    · change (1 - max 0 (1 - g T / f T)) * f T ≤ g T
      have hf_pos : 0 < f T := lt_of_le_of_ne (hf_nonneg T) (Ne.symm hf0)
      have h1 : 1 - g T / f T ≤ max 0 (1 - g T / f T) := le_max_right _ _
      have h2 : 1 - max 0 (1 - g T / f T) ≤ g T / f T := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hf_pos)
      rwa [div_mul_cancel₀ _ hf0] at h3
