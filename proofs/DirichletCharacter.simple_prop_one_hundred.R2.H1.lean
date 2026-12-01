import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2

/-!
Proof of `OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1`:
if for every integer `j ≥ 1`, eventually `(j - 1) * N(T, 2T) ≤ j * Ns(T, 2T)`,
then setting `o(T) = 0` when `N(T, 2T) = 0` and `max 0 (1 - Ns(T, 2T) / N(T, 2T))`
otherwise satisfies `o =o[atTop] 1` and `(1 - o(T)) * N(T, 2T) ≤ Ns(T, 2T)` for all `T > 0`.
-/

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1 := by
  unfold OMA.R_DirichletCharacter_simple_prop_one_hundred_R2.H1
  intro M _ χ h
  let f : ℝ → ℕ := fun T => ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T)
  let g : ℝ → ℕ := fun T => ZetaZeros.Ns (DirichletCharacter.LFunction χ) T (2 * T)
  let o : ℝ → ℝ := fun T => if (f T : ℝ) = 0 then 0 else max 0 (1 - (g T : ℝ) / (f T : ℝ))
  refine ⟨o, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    let j : ℕ := Nat.ceil (1 / c) + 1
    have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hj_ge : 1 / c < (j : ℝ) := by
      have hceil : 1 / c ≤ (Nat.ceil (1 / c) : ℝ) := Nat.le_ceil (1 / c)
      have hj_cast : (j : ℝ) = (Nat.ceil (1 / c) : ℝ) + 1 := by simp [j]
      linarith
    have hcj : 1 < c * (j : ℝ) := by
      have hmul : (1 / c) * c < (j : ℝ) * c := mul_lt_mul_of_pos_right hj_ge hc
      rw [div_mul_cancel₀ _ hc.ne'] at hmul
      linarith
    obtain ⟨T₀, hT₀⟩ := h j hj1
    rw [Filter.eventually_atTop]
    refine ⟨T₀, fun T hT => ?_⟩
    have ho_nonneg : 0 ≤ o T := by
      dsimp only [o]
      split_ifs
      · exact le_refl 0
      · exact le_max_left 0 _
    have hnorm1 : ‖(1 : ℝ → ℝ) T‖ = 1 := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg ho_nonneg, hnorm1, mul_one]
    dsimp only [o]
    split_ifs with ha0
    · exact hc.le
    · apply max_le hc.le
      have ha_pos : (0 : ℝ) < (f T : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha0)
      have hnat : (j - 1) * f T ≤ j * g T := hT₀ T hT
      have hreal : ((j : ℝ) - 1) * (f T : ℝ) ≤ (j : ℝ) * (g T : ℝ) := by
        have h1 : (((j - 1) * f T : ℕ) : ℝ) ≤ ((j * g T : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj1, Nat.cast_one] at h1
        exact h1
      have h2 : ((j : ℝ) - c * (j : ℝ)) * (f T : ℝ) ≤ ((j : ℝ) - 1) * (f T : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
      have hprod : (j : ℝ) * ((1 - c) * (f T : ℝ)) ≤ (j : ℝ) * (g T : ℝ) := by
        have hring : (j : ℝ) * ((1 - c) * (f T : ℝ)) = ((j : ℝ) - c * (j : ℝ)) * (f T : ℝ) := by ring
        linarith
      have hlin : (1 - c) * (f T : ℝ) ≤ (g T : ℝ) := le_of_mul_le_mul_left hprod hj_pos
      have hdiv : (1 - c) * (f T : ℝ) ≤ ((g T : ℝ) / (f T : ℝ)) * (f T : ℝ) := by
        rw [div_mul_cancel₀ _ ha0]
        exact hlin
      have hle : 1 - c ≤ (g T : ℝ) / (f T : ℝ) := le_of_mul_le_mul_right hdiv ha_pos
      linarith
  · intro T _hT
    dsimp only [o]
    split_ifs with ha0
    · change (1 - 0) * (f T : ℝ) ≤ (g T : ℝ)
      rw [ha0, mul_zero]
      exact Nat.cast_nonneg _
    · change (1 - max 0 (1 - (g T : ℝ) / (f T : ℝ))) * (f T : ℝ) ≤ (g T : ℝ)
      have ha_pos : (0 : ℝ) < (f T : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha0)
      have hmax : 1 - (g T : ℝ) / (f T : ℝ) ≤ max 0 (1 - (g T : ℝ) / (f T : ℝ)) := le_max_right _ _
      have hmul : (1 - max 0 (1 - (g T : ℝ) / (f T : ℝ))) * (f T : ℝ) ≤
          ((g T : ℝ) / (f T : ℝ)) * (f T : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
      rwa [div_mul_cancel₀ _ ha0] at hmul
